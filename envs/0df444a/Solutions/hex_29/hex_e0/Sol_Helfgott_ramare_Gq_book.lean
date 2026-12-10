-- Prove2me | solution 1 for Helfgott.ramare_Gq_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-10T02:46:19.629249+00:00
-- url     : https://prove2.me/submissions/2dfa46ab-2dee-46b1-9cda-78228eb4c7a8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_21.hex_eb.Def_Helfgott_BookConstants
import Definitions.hex_fb.hex_87.Def_Helfgott_LSQQuot
import Theorems.hex_41.hex_e8.Thm_Helfgott_ramare_const_bounds_book_v2
import Theorems.hex_77.hex_f4.Thm_Helfgott_ramare_error_bound_book_v2
open MeasureTheory Set Finset
open scoped BigOperators ArithmeticFunction.Moebius

theorem solution : ∃ c : ℝ, 1.3325822 ≤ c ∧ c ≤ 1.3325823 ∧ ∀ d : ℕ, 1 ≤ d → ∀ R : ℝ, 1 ≤ R →
    |Helfgott.Gq d R - (Nat.totient d / d) * (Real.log R + c + Helfgott.Sq d)| ≤ 7.284 * R ^ (-(1 / 3 : ℝ)) * Helfgott.f1q d := by
  refine ⟨Real.eulerMascheroniConstant + (∑' q : ℕ, if q.Prime then Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) else 0), ?_, ?_, ?_⟩
  · exact Helfgott.ramare_const_bounds_book_v2.1
  · exact Helfgott.ramare_const_bounds_book_v2.2
  · intro d hd R hR
    simpa [add_assoc] using Helfgott.ramare_error_bound_book_v2 d hd R hR
