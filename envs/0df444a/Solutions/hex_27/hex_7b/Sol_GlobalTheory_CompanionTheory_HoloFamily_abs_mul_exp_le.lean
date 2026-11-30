-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HoloFamily.abs_mul_exp_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:03:30.910447+00:00
-- url     : https://prove2.me/submissions/059033a4-6b75-4c63-9ffa-87348ae360ac

import Mathlib
import Definitions.hex_37.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnLaplaceIntegralRightHalf
import Theorems.hex_17.hex_6d.Thm_GlobalTheory_CompanionTheory_HoloFamily_abs_le_exp_add_exp_neg
import Theorems.hex_3b.hex_99.Thm_GlobalTheory_CompanionTheory_HoloFamily_exp_mul_le_add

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
theorem _root_.solution (σ t y : ℝ) (hσ : 0 < σ) (h1 : 3 * σ / 4 ≤ t) (h2 : t ≤ 5 * σ / 4) :
    |y| * Real.exp (t * y) ≤ (4 / σ) * (Real.exp (σ / 2 * y) + 2 * Real.exp (σ * y)
      + Real.exp (3 * σ / 2 * y)) := by
  have hδ : 0 < σ / 4 := by positivity
  have hA := abs_le_exp_add_exp_neg (σ / 4) y hδ
  have hB := exp_mul_le_add (3 * σ / 4) (5 * σ / 4) t y h1 h2
  have hm := mul_le_mul hA hB (Real.exp_pos _).le
    (div_nonneg (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hδ.le)
  refine hm.trans (le_of_eq ?_)
  have e1 : Real.exp (σ / 4 * y) * Real.exp (3 * σ / 4 * y) = Real.exp (σ * y) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (σ / 4 * y) * Real.exp (5 * σ / 4 * y) = Real.exp (3 * σ / 2 * y) := by
    rw [← Real.exp_add]; congr 1; ring
  have e3 : Real.exp (-(σ / 4 * y)) * Real.exp (3 * σ / 4 * y) = Real.exp (σ / 2 * y) := by
    rw [← Real.exp_add]; congr 1; ring
  have e4 : Real.exp (-(σ / 4 * y)) * Real.exp (5 * σ / 4 * y) = Real.exp (σ * y) := by
    rw [← Real.exp_add]; congr 1; ring
  have : (Real.exp (σ / 4 * y) + Real.exp (-(σ / 4 * y))) / (σ / 4) *
      (Real.exp (3 * σ / 4 * y) + Real.exp (5 * σ / 4 * y))
      = (4 / σ) * (Real.exp (σ / 4 * y) * Real.exp (3 * σ / 4 * y)
        + Real.exp (σ / 4 * y) * Real.exp (5 * σ / 4 * y)
        + Real.exp (-(σ / 4 * y)) * Real.exp (3 * σ / 4 * y)
        + Real.exp (-(σ / 4 * y)) * Real.exp (5 * σ / 4 * y)) := by
    field_simp
    ring
  rw [this, e1, e2, e3, e4]
  ring
end GlobalTheory.CompanionTheory.HoloFamily
