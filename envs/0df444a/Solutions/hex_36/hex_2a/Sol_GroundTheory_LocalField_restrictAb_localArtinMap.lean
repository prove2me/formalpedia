-- Prove2me | solution 1 for GroundTheory.LocalField.restrictAb_localArtinMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:27:51.979317+00:00
-- url     : https://prove2.me/submissions/e58681f7-5a7c-48f7-9cd4-aef3b4449dea

import Mathlib
import Definitions.hex_56.hex_2b.Def_GroundTheory_LocalFields_MaximalAbelianExtension
import Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal
import Definitions.hex_7c.hex_51.Def_GroundTheory_LocalFields_Existence
import Definitions.hex_4e.hex_94.Def_GroundTheory_LocalFields_LocalArtinMap
import Theorems.hex_51.hex_bf.Thm_GroundTheory_LocalField_localArtinMap_apply
import Theorems.hex_a6.hex_5a.Thm_GroundTheory_LocalField_restrictAb_topologicalAbelianizationEquiv_eq_abelianRestrict
import Theorems.hex_df.hex_50.Thm_GroundTheory_LocalField_abelianRestrict_localReciprocityLimit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open Abstract ValuativeRel GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
namespace GroundTheory.LocalField
theorem _root_.solution (L : IntermediateField K Ω) [FiniteDimensional K L]
    [IsAbelianGalois K L] (x : Kˣ) :
    restrictAb L (le_maximalAbelianExtension L) (localArtinMap K Ω x) =
      (localReciprocityAbelian L).symm (x : Kˣ ⧸ (normUnits K L).range) := by
  rw [localArtinMap_apply, restrictAb_topologicalAbelianizationEquiv_eq_abelianRestrict,
    abelianRestrict_localReciprocityLimit]
end GroundTheory.LocalField
