-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FGHS22.lemma_4_3_cells
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:12:32.731464+00:00
-- url     : https://prove2.me/submissions/8f3fa3ab-a325-4753-a9cb-106567cf5da2

import Mathlib
import Theorems.hex_af.hex_dd.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_lemma_4_3_cells_tmpl
import Theorems.hex_46.hex_2d.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_lemma_4_3_cells_lab
import Theorems.hex_21.hex_7a.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_lemma_4_3_cells_seam

open NetworkEquilibriumCLS.LinearNash.FGHS22

theorem split_coord (K V : ℕ) (hK : 0 < K) (X : ℤ) (hX0 : 0 ≤ X) (hXN : X + 1 ≤ ((V * K : ℕ) : ℤ)) :
    ∃ b : ℕ, ∃ i : ℤ, b < V ∧ 0 ≤ i ∧ i + 1 ≤ K ∧ X = b * K + i := by
  refine ⟨X.toNat / K, (X.toNat % K : ℕ), ?_, by positivity, ?_, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul hK]
    have : X.toNat + 1 ≤ V * K := by omega
    omega
  · have := Nat.mod_lt X.toNat hK
    omega
  · have h := Nat.div_add_mod X.toNat K
    have h2 : ((X.toNat / K * K + X.toNat % K : ℕ) : ℤ) = X := by
      rw [mul_comm, h]; exact Int.toNat_of_nonneg hX0
    rw [Nat.cast_add, Nat.cast_mul] at h2
    linarith

theorem solution (I : AbsInst) (hI : I.Valid) (X Y : ℤ) (hX0 : 0 ≤ X) (hXN : X + 1 ≤ I.N)
    (hY0 : 0 ≤ Y) (hYN : Y + 1 ≤ I.N) (hR : ¬ I.CellInRegion X Y) :
    labCheck (I.gridPt X Y) (I.gridPt X (Y + 1)) (I.gridPt (X + 1) Y) (I.gridPt (X + 1) (Y + 1))
      (decide (X = 0)) (decide (X + 1 = I.N)) (decide (Y = 0)) (decide (Y + 1 = I.N)) = true := by
  have hK : 0 < I.K := by unfold AbsInst.K AbsInst.U; positivity
  obtain ⟨bx, i, hbx, hi0, hiK, rfl⟩ := split_coord I.K I.V hK X hX0 hXN
  obtain ⟨by', j, hby, hj0, hjK, rfl⟩ := split_coord I.K I.V hK Y hY0 hYN
  by_cases hs : (i + 1 = I.K ∧ bx + 1 < I.V) ∨ (j + 1 = I.K ∧ by' + 1 < I.V)
  · exact lemma_4_3_cells_seam I hI bx by' hbx hby i j hi0 hj0 hiK hjK hs hR
  · have hi : i + 1 < I.K ∨ (i + 1 = I.K ∧ bx + 1 = I.V) := by
      rcases lt_or_eq_of_le hiK with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, by omega⟩
    have hj : j + 1 < I.K ∨ (j + 1 = I.K ∧ by' + 1 = I.V) := by
      rcases lt_or_eq_of_le hjK with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, by omega⟩
    by_cases ht : I.bigType (bx + 1) (by' + 1) = .LA ∨ I.bigType (bx + 1) (by' + 1) = .LB
    · exact lemma_4_3_cells_lab I hI bx by' hbx hby i j hi0 hj0 hi hj ht hR
    · push Not at ht
      exact lemma_4_3_cells_tmpl I hI bx by' hbx hby i j hi0 hj0 hi hj ht hR
