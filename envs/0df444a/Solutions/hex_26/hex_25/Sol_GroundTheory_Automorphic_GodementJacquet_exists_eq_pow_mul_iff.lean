-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.exists_eq_pow_mul_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:34:58.825729+00:00
-- url     : https://prove2.me/submissions/3dac5498-cde9-42c4-964f-40f38ccb2f83

import Mathlib
import Definitions.hex_89.hex_79.Def_GroundTheory_AutomorphicForms_GL2_GJZetaDefs
import Definitions.hex_9f.hex_7c.Def_GroundTheory_AutomorphicForms_GL2_ExistsEqPowMulOfValuationLe
import Definitions.hex_26.hex_ba.Def_GroundTheory_AutomorphicForms_GL2_GJLeviSupport
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
import Definitions.hex_90.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaBlocks
import Theorems.hex_3c.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_uniformizer_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution {r : ℕ} {y : F} :
    (∃ a ∈ 𝒪[F], y = (uniformizer F : F) ^ r * a) ↔
      (uniformizer F : F) ^ (-(r : ℤ)) * y ∈ 𝒪[F] := by
  have hϖ := Cartan.uniformizer_ne_zero F
  constructor
  · rintro ⟨a, ha, rfl⟩
    rwa [← mul_assoc, _root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hϖ), one_mul]
  · intro h
    refine ⟨_, h, ?_⟩
    rw [← mul_assoc, _root_.zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hϖ), one_mul]
end GroundTheory.Automorphic.GodementJacquet
