-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HoloFamily.abs_le_exp_add_exp_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:55:40.336818+00:00
-- url     : https://prove2.me/submissions/cee1278d-fe17-44a9-92ff-35292b3470c4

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
theorem _root_.solution (δ y : ℝ) (hδ : 0 < δ) :
    |y| ≤ (Real.exp (δ * y) + Real.exp (-(δ * y))) / δ := by
  rw [le_div_iff₀ hδ]
  have h1 := Real.add_one_le_exp (δ * y)
  have h2 := Real.add_one_le_exp (-(δ * y))
  have e1 := Real.exp_pos (δ * y)
  have e2 := Real.exp_pos (-(δ * y))
  rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith
end GlobalTheory.CompanionTheory.HoloFamily
