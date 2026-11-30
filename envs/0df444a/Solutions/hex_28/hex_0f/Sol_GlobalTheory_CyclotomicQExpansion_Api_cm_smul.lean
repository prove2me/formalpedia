-- Prove2me | solution 1 for GlobalTheory.CyclotomicQExpansion.Api.cm_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:31:11.521298+00:00
-- url     : https://prove2.me/submissions/968ee9b9-ba54-4636-afd1-2a3c8d57d4ef

import Mathlib
import Definitions.hex_d2.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Letter
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open GlobalTheory GlobalTheory.CyclotomicQExpansion
open GlobalTheory.KZ
variable {R : Type*} [CommRing R]
open GlobalTheory.CyclotomicQExpansion.Api
namespace GlobalTheory.CyclotomicQExpansion.Api
attribute [local simp] _root_.GlobalTheory.CyclotomicQExpansion.Api.coeff_cm
theorem _root_.solution (c : ℚ → R) (t : R) (φ : HahnSeries ℚ R) : cm c (t • φ) = t • cm c φ := by
  ext r; simp [mul_left_comm]
end GlobalTheory.CyclotomicQExpansion.Api
