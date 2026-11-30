-- Prove2me | solution 1 for N4Code.dRow23_sum_decomp_general
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:22:44.773005+00:00
-- url     : https://prove2.me/submissions/a88fc0e8-1350-42c8-8358-340e8984368b

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_2b.hex_06.Thm_N4Code_dRow_eq_indicator_sum


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (i j : Fin 4) (y : Word n) :
    ∃ K : ℕ, dRow C i y + dRow C j y =
      hammingDist (row C i) (row C j) + 2 * K := by
  refine ⟨∑ u : Fin n, if colBit i (C u) = colBit j (C u) then
    (if Bool.xor (colBit i (C u)) (y u) = true then 1 else 0) else 0, ?_⟩
  rw [dRow_eq_indicator_sum, dRow_eq_indicator_sum]
  rw [← Finset.sum_add_distrib]
  rw [hammingDist, hammingWeight]
  rw [show 2 * (∑ u : Fin n, if colBit i (C u) = colBit j (C u) then
        (if Bool.xor (colBit i (C u)) (y u) = true then 1 else 0) else 0) =
      ∑ u : Fin n, 2 * (if colBit i (C u) = colBit j (C u) then
        (if Bool.xor (colBit i (C u)) (y u) = true then 1 else 0) else 0) by
        rw [Finset.mul_sum]]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  have hper : (if colBit i (C u) ≠ y u then 1 else 0) +
        (if colBit j (C u) ≠ y u then 1 else 0) =
      (if colBit i (C u) ≠ colBit j (C u) then 1 else 0) +
        2 * (if colBit i (C u) = colBit j (C u) then
           (if Bool.xor (colBit i (C u)) (y u) = true then 1 else 0) else 0) := by
    cases h2 : colBit i (C u) <;> cases h3 : colBit j (C u) <;> cases hy : y u <;>
      simp [Bool.xor]
  rw [hper]
  cases h2 : colBit i (C u) <;> cases h3 : colBit j (C u) <;>
    simp [row, bitXor, Bool.xor, h2, h3]
end N4Code
