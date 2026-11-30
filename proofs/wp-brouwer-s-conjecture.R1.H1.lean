import OMAReductions.R_wp_brouwer_s_conjecture_R1
import Mathlib
open Matrix

namespace BRW

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma lap_apply (x : V → ℝ) (u : V) :
    (G.lapMatrix ℝ *ᵥ x) u = ∑ w, if G.Adj u w then (x u - x w) else 0 := by
  rw [SimpleGraph.lapMatrix_mulVec_apply, SimpleGraph.degree_eq_sum_if_adj, Finset.sum_mul,
    SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs <;> ring

lemma swap_sum (f : V → V → ℝ) :
    (∑ u, ∑ w, if G.Adj u w then f u w else 0) = ∑ u, ∑ w, if G.Adj u w then f w u else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
  simp only [G.adj_comm w u]

lemma deg_add_le {u w : V} (h : G.Adj u w) :
    G.degree u + G.degree w ≤ G.edgeFinset.card + 1 := by
  rw [← G.card_incidenceFinset_eq_degree, ← G.card_incidenceFinset_eq_degree (v := w),
    ← Finset.card_union_add_card_inter]
  have h1 : (G.incidenceFinset u ∪ G.incidenceFinset w).card ≤ G.edgeFinset.card :=
    Finset.card_le_card (Finset.union_subset (G.incidenceFinset_subset u)
      (G.incidenceFinset_subset w))
  have h2 : (G.incidenceFinset u ∩ G.incidenceFinset w).card ≤ 1 := by
    have : G.incidenceFinset u ∩ G.incidenceFinset w ⊆ {s(u, w)} := by
      intro e he
      rw [Finset.mem_inter, SimpleGraph.mem_incidenceFinset, SimpleGraph.mem_incidenceFinset] at he
      rw [Finset.mem_singleton]
      exact (Sym2.mem_and_mem_iff h.ne).mp ⟨he.1.2, he.2.2⟩
    exact (Finset.card_le_card this).trans (by simp)
  omega

lemma deg_sq (y : V → ℝ) (u : V) :
    (∑ w, if G.Adj u w then y w else 0) ^ 2
      ≤ (G.degree u : ℝ) * ∑ w, if G.Adj u w then (y w) ^ 2 else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter, ← G.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter]
  exact sq_sum_le_card_mul_sum_sq

theorem am_bound (x : V → ℝ) (lam : ℝ) (hx : ∃ v, x v ≠ 0)
    (h : G.lapMatrix ℝ *ᵥ x = lam • x) : lam ≤ (G.edgeFinset.card : ℝ) + 1 := by
  set m : ℝ := (G.edgeFinset.card : ℝ) with hm
  have hu : ∀ u, lam * x u = ∑ w, if G.Adj u w then (x u - x w) else 0 := by
    intro u
    rw [← lap_apply, h]
    simp
  set N : ℝ := ∑ u, x u ^ 2 with hN
  set Q : ℝ := ∑ u, ∑ w, if G.Adj u w then (x u - x w) ^ 2 else 0 with hQ
  have hNpos : 0 < N := by
    obtain ⟨v, hv⟩ := hx
    exact lt_of_lt_of_le (by positivity)
      (Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ v))
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun w _ => by
    split_ifs <;> positivity
  have hA : 2 * (lam * N) = Q := by
    have e1 : lam * N = ∑ u, ∑ w, if G.Adj u w then x u * (x u - x w) else 0 := by
      rw [hN, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [show lam * x u ^ 2 = x u * (lam * x u) by ring, hu u, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      split_ifs <;> ring
    have e2 := swap_sum G (fun u w => x u * (x u - x w))
    rw [two_mul]
    nth_rewrite 2 [e1]
    rw [e2, e1, ← Finset.sum_add_distrib, hQ]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> ring
  have hB : 2 * (lam ^ 2 * N) ≤ (m + 1) * Q := by
    have e1 : lam ^ 2 * N ≤ ∑ u, ∑ w, if G.Adj u w then (G.degree u : ℝ) * (x u - x w) ^ 2 else 0 := by
      rw [hN, Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [show lam ^ 2 * x u ^ 2 = (lam * x u) ^ 2 by ring, hu u]
      have := deg_sq G (fun w => x u - x w) u
      refine this.trans (le_of_eq ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      split_ifs <;> ring
    have e2 := swap_sum G (fun u w => (G.degree u : ℝ) * (x u - x w) ^ 2)
    have e3 : (∑ u, ∑ w, if G.Adj u w then (G.degree u : ℝ) * (x u - x w) ^ 2 else 0)
        + (∑ u, ∑ w, if G.Adj u w then (G.degree w : ℝ) * (x w - x u) ^ 2 else 0)
        ≤ (m + 1) * Q := by
      rw [← Finset.sum_add_distrib, hQ, Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ => ?_
      split_ifs with hadj
      · have hd : ((G.degree u : ℝ) + (G.degree w : ℝ)) ≤ m + 1 := by
          have := deg_add_le G hadj
          rw [hm]
          exact_mod_cast this
        nlinarith [sq_nonneg (x u - x w)]
      · simp
    rw [← e2] at e3
    linarith
  by_contra hcon
  rw [not_le] at hcon
  have hlam : 0 < lam := lt_of_le_of_lt (by positivity) hcon
  have h1 : 2 * (lam ^ 2 * N) ≤ (m + 1) * (2 * (lam * N)) := by rw [hA]; exact hB
  have h2 : 0 < lam * N := mul_pos hlam hNpos
  nlinarith

theorem eig_bound (v : V) :
    (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues v ≤ (G.edgeFinset.card : ℝ) + 1 := by
  set hH := G.isHermitian_lapMatrix (R := ℝ)
  have h := hH.mulVec_eigenvectorBasis v
  refine am_bound G _ _ ?_ h
  by_contra hcon
  rw [not_exists] at hcon
  have hz : hH.eigenvectorBasis v = 0 := by
    ext w
    have := hcon w
    simpa using this
  exact hH.eigenvectorBasis.orthonormal.ne_zero v hz

theorem eig0_bound (j : Fin (Fintype.card V)) :
    (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ j ≤ (G.edgeFinset.card : ℝ) + 1 := by
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have := eig_bound G (e j)
  simpa [Matrix.IsHermitian.eigenvalues, e] using this

end BRW

theorem OMA.solution : OMA.R_wp_brouwer_s_conjecture_R1.H1 := by
  intro V _ _ G _ hV _
  exact BRW.eig0_bound G _
