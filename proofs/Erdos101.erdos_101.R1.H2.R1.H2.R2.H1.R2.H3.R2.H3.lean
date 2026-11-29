import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R2_H3_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R2_H3_R2.H3 := by
  intro h1 h2 h3 s1 t h ht
  linear_combination h - ht
