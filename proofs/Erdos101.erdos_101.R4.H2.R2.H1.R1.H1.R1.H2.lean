import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H1_R1_H1_R1
import Mathlib

namespace E101curve

open Finset MvPolynomial

theorem card_pairs (d : ℕ) :
    2 * ((range (d + 1)).biUnion (fun k => antidiagonal k)).card = (d + 1) * (d + 2) := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, Finset.card_union_of_disjoint,
      Finset.Nat.card_antidiagonal]
    · rw [Nat.mul_add, ih]; ring
    · rw [Finset.disjoint_left]
      intro x hx hx2
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      obtain ⟨k, hk, hxk⟩ := Finset.mem_biUnion.mp hx2
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxk
      have := Finset.mem_range.mp hk
      omega

theorem natCard_pairs (d : ℕ) :
    Nat.card {x : ℕ × ℕ // x.1 + x.2 ≤ d} = (d + 1) * (d + 2) / 2 := by
  have h : Nat.card {x : ℕ × ℕ // x.1 + x.2 ≤ d}
      = ((range (d + 1)).biUnion (fun k => antidiagonal k)).card := by
    apply Nat.subtype_card
    intro x
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal]
    constructor
    · rintro ⟨k, hk, hxk⟩; omega
    · intro hx; exact ⟨x.1 + x.2, by omega, rfl⟩
  rw [h]
  have := card_pairs d
  omega

theorem finrank_deg (d : ℕ) :
    Module.finrank ℝ (restrictTotalDegree (Fin 2) ℝ d) = (d + 1) * (d + 2) / 2 := by
  have h1 := Module.finrank_eq_nat_card_basis
    (basisRestrictSupport ℝ {n : Fin 2 →₀ ℕ | (n.sum fun _ e => e) ≤ d})
  have h2 : Nat.card ({n : Fin 2 →₀ ℕ | (n.sum fun _ e => e) ≤ d} : Set (Fin 2 →₀ ℕ))
      = Nat.card {x : ℕ × ℕ // x.1 + x.2 ≤ d} := by
    apply Nat.card_congr
    refine (Finsupp.equivFunOnFinite.trans (finTwoArrowEquiv ℕ)).subtypeEquiv ?_
    intro n
    simp only [Set.mem_ofPred_eq, Equiv.trans_apply]
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    rfl
  rw [← natCard_pairs d, ← h2]
  exact h1


theorem exists_kernel {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {ι : Type*} [Fintype ι] (φ : ι → Module.Dual ℝ V)
    (h : Fintype.card ι < Module.finrank ℝ V) :
    ∃ F : V, F ≠ 0 ∧ ∀ i, φ i F = 0 := by
  have hk : LinearMap.ker (LinearMap.pi φ) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by rw [Module.finrank_fintype_fun_eq_card]; exact h)
  obtain ⟨F, hF, hF0⟩ := (Submodule.ne_bot_iff _).mp hk
  refine ⟨F, hF0, fun i => ?_⟩
  have := LinearMap.mem_ker.mp hF
  exact congrFun this i

theorem exists_mem_span {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {ι : Type*} [Fintype ι] (φ : ι → Module.Dual ℝ V)
    (h : Fintype.card ι = Module.finrank ℝ V)
    (F : V) (hF : F ≠ 0) (h0 : ∀ i, φ i F = 0) :
    ∃ j, φ j ∈ Submodule.span ℝ (φ '' (Set.univ \ {j})) := by
  by_contra hcon
  push Not at hcon
  have hli : LinearIndependent ℝ φ := linearIndependent_iff_notMem_span.mpr hcon
  have htop : Submodule.span ℝ (Set.range φ) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by rw [h, Subspace.dual_finrank_eq])
  apply hF
  rw [← Module.forall_dual_apply_eq_zero_iff ℝ F]
  intro ψ
  have hψ : ψ ∈ Submodule.span ℝ (Set.range φ) := by rw [htop]; trivial
  have hle : Submodule.span ℝ (Set.range φ) ≤ LinearMap.ker (Module.Dual.eval ℝ V F) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact h0 i
  exact hle hψ

theorem aux (d D : ℕ) (hDpos : 0 < D)
    (hfin : Module.finrank ℝ (restrictTotalDegree (Fin 2) ℝ d) = D)
    (a : ℝ) (ha : 0 < a) (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (T : Finset (Fin D → ↥S))
    (hT : ∀ t ∈ T, ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      ∀ j, eval (fun i => (t j).val i) F = 0)
    (hS : a * (S.card : ℝ) ^ D ≤ T.card)
    (hcon : ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
      ∀ Z : Finset (EuclideanSpace ℝ (Fin 2)), Z ⊆ S →
      (∀ p ∈ Z, eval (fun i => p i) F = 0) →
      (Z.card : ℝ) < a / (2 * (D : ℝ)) * S.card) : False := by
  classical
  have hDR : (0 : ℝ) < D := by exact_mod_cast hDpos
  have hSpos : (0 : ℝ) < S.card := by
    have h := hcon 1 one_ne_zero (by simp) ∅ (Finset.empty_subset _) (by simp)
    have hb : 0 < a / (2 * (D : ℝ)) := by positivity
    simp only [Finset.card_empty, Nat.cast_zero] at h
    exact (pos_iff_pos_of_mul_pos h).mp hb
  have hev : ∀ (p : EuclideanSpace ℝ (Fin 2)) (F : restrictTotalDegree (Fin 2) ℝ d),
      (((aeval (fun i => p i) : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] ℝ).toLinearMap ∘ₗ
        (restrictTotalDegree (Fin 2) ℝ d).subtype :
          Module.Dual ℝ (restrictTotalDegree (Fin 2) ℝ d))) F
        = eval (fun i => p i) F.val := by
    intro p F
    simp [MvPolynomial.aeval_eq_eval]
  let ev : EuclideanSpace ℝ (Fin 2) → Module.Dual ℝ (restrictTotalDegree (Fin 2) ℝ d) :=
    fun p => (aeval (fun i => p i) : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] ℝ).toLinearMap ∘ₗ
        (restrictTotalDegree (Fin 2) ℝ d).subtype
  let B : Fin D → Finset (Fin D → ↥S) := fun j => Finset.univ.filter (fun t =>
      ev (t j).val ∈ Submodule.span ℝ ((fun i => ev (t i).val) '' (Set.univ \ {j})))
  have hsub : T ⊆ Finset.univ.biUnion B := by
    intro t ht
    obtain ⟨F, hF0, hFd, hFz⟩ := hT t ht
    obtain ⟨j, hj⟩ := exists_mem_span (fun i => ev (t i).val) (by simp [hfin])
      (⟨F, (mem_restrictTotalDegree _ _ _).mpr hFd⟩ : restrictTotalDegree (Fin 2) ℝ d)
      (by intro h; exact hF0 (congrArg Subtype.val h))
      (fun i => by rw [hev]; exact hFz i)
    exact Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  have hB : ∀ j, ((B j).card : ℝ)
      ≤ (S.card : ℝ) ^ (D - 1) * (a / (2 * (D : ℝ)) * S.card) := by
    intro j
    let f : (Fin D → ↥S) → ({i : Fin D // i ≠ j} → ↥S) := fun t i => t i.val
    have h1 : (B j).card
        = ∑ u ∈ (Finset.univ : Finset ({i : Fin D // i ≠ j} → ↥S)),
            ((B j).filter (fun t => f t = u)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    have h2 : ∀ u : {i : Fin D // i ≠ j} → ↥S,
        (((B j).filter (fun t => f t = u)).card : ℝ) ≤ a / (2 * (D : ℝ)) * S.card := by
      intro u
      obtain ⟨Fu, hFu0, hFuz⟩ := exists_kernel
        (fun i : {i : Fin D // i ≠ j} => ev (u i).val)
        (by rw [hfin, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]; omega)
      let Z : Finset (EuclideanSpace ℝ (Fin 2)) :=
        ((B j).filter (fun t => f t = u)).image (fun t => (t j).val)
      have hZS : Z ⊆ S := by
        intro p hp
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hp
        exact (t j).property
      have hZz : ∀ p ∈ Z, eval (fun i => p i) Fu.val = 0 := by
        intro p hp
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨htB, htu⟩ := Finset.mem_filter.mp ht
        have hspan := (Finset.mem_filter.mp htB).2
        have hle : Submodule.span ℝ ((fun i => ev (t i).val) '' (Set.univ \ {j}))
            ≤ LinearMap.ker (Module.Dual.eval ℝ (restrictTotalDegree (Fin 2) ℝ d) Fu) := by
          rw [Submodule.span_le]
          rintro _ ⟨i, hi, rfl⟩
          have hij : i ≠ j := by simpa using hi
          have hti : t i = u ⟨i, hij⟩ := by rw [← htu]
          have := hFuz ⟨i, hij⟩
          rw [← hti] at this
          exact this
        have h3 := hle hspan
        rw [← hev]
        exact h3
      have hcard : ((B j).filter (fun t => f t = u)).card = Z.card := by
        symm
        apply Finset.card_image_of_injOn
        intro t1 h1 t2 h2 heq
        funext i
        by_cases hij : i = j
        · subst hij; exact Subtype.ext heq
        · have e1 := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
          have e2 := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
          exact congrFun (e1.trans e2.symm) ⟨i, hij⟩
      rw [hcard]
      exact (hcon Fu.val (fun h => hFu0 (Subtype.ext h))
        ((mem_restrictTotalDegree _ _ _).mp Fu.property) Z hZS hZz).le
    rw [h1]
    push_cast
    calc ∑ u : {i : Fin D // i ≠ j} → ↥S, (((B j).filter (fun t => f t = u)).card : ℝ)
        ≤ ∑ _u : {i : Fin D // i ≠ j} → ↥S, a / (2 * (D : ℝ)) * S.card :=
          Finset.sum_le_sum (fun u _ => h2 u)
      _ = (S.card : ℝ) ^ (D - 1) * (a / (2 * (D : ℝ)) * S.card) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
            Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique, nsmul_eq_mul]
          push_cast
          ring
  have hTle : (T.card : ℝ) ≤ D * ((S.card : ℝ) ^ (D - 1) * (a / (2 * (D : ℝ)) * S.card)) := by
    calc (T.card : ℝ) ≤ ((Finset.univ.biUnion B).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ j : Fin D, ((B j).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin D, ((S.card : ℝ) ^ (D - 1) * (a / (2 * (D : ℝ)) * S.card)) :=
          Finset.sum_le_sum (fun j _ => hB j)
      _ = D * ((S.card : ℝ) ^ (D - 1) * (a / (2 * (D : ℝ)) * S.card)) := by simp
  have hpow : (S.card : ℝ) ^ (D - 1) * S.card = (S.card : ℝ) ^ D := by
    rw [← pow_succ]
    congr 1
    omega
  have hval : (D : ℝ) * ((S.card : ℝ) ^ (D - 1) * (a / (2 * (D : ℝ)) * S.card))
      = a / 2 * (S.card : ℝ) ^ D := by
    rw [← hpow]
    field_simp
  have hpos : 0 < (S.card : ℝ) ^ D := pow_pos hSpos D
  nlinarith

end E101curve

open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R1_H1_R1.H2 := by
  intro d a ha
  have hDpos : 0 < (d + 1) * (d + 2) / 2 :=
    Nat.div_pos (by nlinarith) (by norm_num)
  refine ⟨a / (2 * (((d + 1) * (d + 2) / 2 : ℕ) : ℝ)), by positivity, ?_⟩
  intro S hS
  by_contra hcon
  push Not at hcon
  refine E101curve.aux d _ hDpos (E101curve.finrank_deg d) a ha S _ ?_ hS ?_
  · intro t ht
    exact (Finset.mem_filter.mp ht).2
  · intro F hF hFd Z hZS hZz
    refine lt_of_le_of_lt ?_ (hcon F hF hFd)
    have : Z ⊆ S.filter (fun p => MvPolynomial.eval (fun i => p i) F = 0) := by
      intro p hp
      exact Finset.mem_filter.mpr ⟨hZS hp, hZz p hp⟩
    exact_mod_cast Finset.card_le_card this
