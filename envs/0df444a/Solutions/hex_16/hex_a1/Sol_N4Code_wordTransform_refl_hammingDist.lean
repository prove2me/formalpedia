-- Prove2me | solution 1 for N4Code.wordTransform_refl_hammingDist
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:01:41.108389+00:00
-- url     : https://prove2.me/submissions/f610ee47-fa3a-4f11-852f-dd6d734f4f81

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (f : Fin n → Bool) (x y : Word n) :
    hammingDist (wordTransform (Equiv.refl (Fin n)) f x) (wordTransform (Equiv.refl (Fin n)) f y) = hammingDist x y := by
  unfold hammingDist hammingWeight bitXor wordTransform
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : f t <;> simp [h]
end N4Code
