-- Prove2me | solution 1 for GroundTheory.LocalField.abelianRestrict_topAbelianizationEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:19:05.658223+00:00
-- url     : https://prove2.me/submissions/da17f4fe-b551-4021-99a2-0f19b6275594

import Mathlib
import Definitions.hex_ea.hex_7c.Def_GroundTheory_LocalFields_LocalReciprocityFinite
import Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField
open Abstract ValuativeRel
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
variable (L : IntermediateField K Ω) [FiniteDimensional K L] [IsGalois K L]
variable [IsMulCommutative (L ≃ₐ[K] L)]
namespace GroundTheory.LocalField
theorem _root_.solution
    (y : TopologicalAbelianization ((⊤ : OpenSubgroup (Ω ≃ₐ[K] Ω)) : Subgroup (Ω ≃ₐ[K] Ω))) :
    abelianRestrict L (topAbelianizationEquiv K Ω y) =
      baseQuotientEquiv L (abelianizationRestrict (isAbelianExtension_fixingOpenSubgroup L) y) := by
  induction y using QuotientGroup.induction_on with
  | H g => rfl
end GroundTheory.LocalField
