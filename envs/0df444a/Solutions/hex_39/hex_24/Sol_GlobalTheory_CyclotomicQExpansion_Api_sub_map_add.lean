-- Prove2me | solution 1 for GlobalTheory.CyclotomicQExpansion.Api.sub_map_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:40:35.506803+00:00
-- url     : https://prove2.me/submissions/e8db1133-8e11-4ebb-bb13-a71007451a92

import Mathlib
import Definitions.hex_d2.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Letter
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Theorems.hex_e7.hex_40.Thm_GlobalTheory_CyclotomicQExpansion_Api_cm_add
import Theorems.hex_54.hex_f5.Thm_GlobalTheory_CyclotomicQExpansion_Api_scale_add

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
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
open GlobalTheory.CyclotomicQExpansion.Api
attribute [local simp] coeff_cm coeff_qD
omit [Algebra ℚ Ω]
namespace GlobalTheory.CyclotomicQExpansion.Api
theorem _root_.solution (a b d : ℚ) (φ ψ : HahnSeries ℚ Ω) : sub ε a b d (φ + ψ) = sub ε a b d φ + sub ε a b d ψ := by
  simp only [sub, cm_add, scale_add]
end GlobalTheory.CyclotomicQExpansion.Api
