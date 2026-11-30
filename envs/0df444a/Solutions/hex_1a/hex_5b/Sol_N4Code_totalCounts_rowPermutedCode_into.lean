-- Prove2me | solution 1 for N4Code.totalCounts_rowPermutedCode_into
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:04:25.629606+00:00
-- url     : https://prove2.me/submissions/b8c4cffc-3ded-4bcf-9ac0-cd718eda2996

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_7e.hex_67.Thm_N4Code_totalCounts_eq_sum_indicator
import Theorems.hex_8c.hex_25.Thm_N4Code_colOfNat_colVal


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (ρ : Equiv (Fin 4) (Fin 4)) (C : Code n) (A B : Finset ℕ)
    (hA : totalCounts C A = n)
    (hcol : ∀ t : Fin n, colVal (C t) ∈ A)
    (hmaps : ∀ v ∈ A, colVal (rowPermute ρ (colOfNat v)) ∈ B) :
    totalCounts (rowPermutedCode ρ C) B = n := by
  rw [totalCounts_eq_sum_indicator]
  rw [totalCounts_eq_sum_indicator] at hA
  trans ∑ u : Fin n, if colVal (C u) ∈ A then 1 else 0
  · apply Finset.sum_congr rfl
    intro t _
    have hcv : colVal (C t) ∈ A := hcol t
    unfold rowPermutedCode
    rw [show rowPermute ρ (C t) = rowPermute ρ (colOfNat (colVal (C t))) by rw [colOfNat_colVal (C t)]]
    have hmem : colVal (rowPermute ρ (colOfNat (colVal (C t)))) ∈ B := hmaps (colVal (C t)) hcv
    simp [hcv, hmem]
  · exact hA
end N4Code
