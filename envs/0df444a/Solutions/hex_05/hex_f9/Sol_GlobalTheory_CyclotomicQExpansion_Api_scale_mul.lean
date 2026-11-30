-- Prove2me | solution 1 for GlobalTheory.CyclotomicQExpansion.Api.scale_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:30:16.827501+00:00
-- url     : https://prove2.me/submissions/0f48c57a-fec5-4eeb-920c-afa428091eeb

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
attribute [local simp] _root_.GlobalTheory.CyclotomicQExpansion.Api.coeff_qD
theorem _root_.solution (a : ℚ) (φ ψ : HahnSeries ℚ R) : scale a (φ * ψ) = scale a φ * scale a ψ := by
  by_cases ha : 0 < a
  · simp only [scale, dif_pos ha]
    exact HahnSeries.embDomain_mul _ (fun x y => mul_add a x y) φ ψ
  · simp [scale, ha]
end GlobalTheory.CyclotomicQExpansion.Api
