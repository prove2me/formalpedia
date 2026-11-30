-- Prove2me | solution 1 for GlobalTheory.T.periodic_nonneg_integral_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:24:21.141348+00:00
-- url     : https://prove2.me/submissions/051100de-4928-4611-b4ff-1487734b2806

import Mathlib
import Definitions.hex_1f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicNonnegIntegralPos
import Mathlib
import Definitions.hex_37.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicNonnegIntegralPosStatement
import Theorems.hex_ea.hex_15.Thm_GlobalTheory_integral_unitCube_pos_of_periodic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] (f : (ι → ℝ) → ℝ), Continuous f → (∀ x, 0 ≤ f x) → (∀ (x : ι → ℝ) (n : ι → ℤ), f (x + fun i => (n i : ℝ)) = f x) → (∃ x, f x ≠ 0) → 0 < ∫ x in Icc (0 : ι → ℝ) 1, f x := by
  first | exact @GlobalTheory.integral_unitCube_pos_of_periodic | exact GlobalTheory.integral_unitCube_pos_of_periodic | (intros; apply GlobalTheory.integral_unitCube_pos_of_periodic <;> assumption)
end _root_.GlobalTheory.T
