-- Prove2me | solution 1 for GlobalTheory.CyclotomicQExpansion.Api.hq_eq_uq_of_isAlgClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:42:50.00206+00:00
-- url     : https://prove2.me/submissions/6945340a-286e-42ea-b920-91fd748cb286

import Mathlib
import Definitions.hex_d2.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Letter
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Theorems.hex_fb.hex_e1.Thm_GlobalTheory_CyclotomicQExpansion_Api_exists_root_of_isAlgClosed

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
theorem _root_.solution [IsAlgClosed Ω] {q : ℕ} (hq0 : 0 < q) {φ : HahnSeries ℚ Ω} (hφ : IsLat 1 φ) :
    hq ε q φ = uq q φ := hq_eq_uq hq0 (exists_root_of_isAlgClosed ε hq0) hφ
end GlobalTheory.CyclotomicQExpansion.Api
