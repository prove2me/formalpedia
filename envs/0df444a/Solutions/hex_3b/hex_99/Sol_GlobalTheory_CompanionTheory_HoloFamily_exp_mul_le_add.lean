-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HoloFamily.exp_mul_le_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:55:51.986544+00:00
-- url     : https://prove2.me/submissions/a4648b42-cf02-44d9-bc54-951d3d32ff29

import Mathlib
import Definitions.hex_37.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnLaplaceIntegralRightHalf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HoloFamily
namespace GlobalTheory.CompanionTheory.HoloFamily
theorem _root_.solution (a b t y : ℝ) (ha : a ≤ t) (hb : t ≤ b) :
    Real.exp (t * y) ≤ Real.exp (a * y) + Real.exp (b * y) := by
  rcases le_total 0 y with hy | hy
  · have : Real.exp (t * y) ≤ Real.exp (b * y) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb hy)
    have := Real.exp_pos (a * y)
    linarith
  · have : Real.exp (t * y) ≤ Real.exp (a * y) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right ha hy)
    have := Real.exp_pos (b * y)
    linarith
end GlobalTheory.CompanionTheory.HoloFamily
