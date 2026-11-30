-- Prove2me | solution 1 for GlobalTheory.Sieg.Model.norm_ee
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:21:40.115285+00:00
-- url     : https://prove2.me/submissions/4e2df08b-f48b-4c5d-992a-b05077f22c70

import Mathlib
import Definitions.hex_70.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CthFac
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane
open GlobalTheory GlobalTheory.Sieg GlobalTheory.Sieg.Model
namespace GlobalTheory.Sieg.Model
theorem _root_.solution (z : ℂ) : ‖ee z‖ = Real.exp (-(2 * Real.pi * z.im)) := by
  simp [ee, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
end GlobalTheory.Sieg.Model
