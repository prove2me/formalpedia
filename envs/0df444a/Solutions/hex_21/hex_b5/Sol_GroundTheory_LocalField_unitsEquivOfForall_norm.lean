-- Prove2me | solution 1 for GroundTheory.LocalField.unitsEquivOfForall_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T07:58:07.475958+00:00
-- url     : https://prove2.me/submissions/12f20b3d-56eb-407f-9518-0e136fdfb7cf

import Mathlib
import Definitions.hex_39.hex_77.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ExistsOpenSubgroupMemFixedModule
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
import Definitions.hex_78.hex_96.Def_GroundTheory_LocalFields_LocalAxiomTransport
import Definitions.hex_b1.hex_3e.Def_GroundTheory_LocalFields_LocalAxiomDictionary
import Theorems.hex_01.hex_e3.Thm_GroundTheory_LocalField_coe_norm_eq_algebraMap_norm
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.coe_normUnits



set_option autoImplicit false
open GroundTheory GroundTheory.LocalField
open Abstract IntermediateField
variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
variable (K' L' : Subgroup (Ω ≃ₐ[K] Ω)) {E F : IntermediateField K Ω} (hEF : E ≤ F)
  (hK : E.fixingSubgroup = K') (hL : F.fixingSubgroup = L')
namespace GroundTheory.LocalField
theorem _root_.solution [FiniteDimensional K F] [(L'.subgroupOf K').FiniteIndex]
    (a : fixedModule Ωˣ L') :
    unitsEquivOfForall K' E (mem_iff_forall_of_fixingSubgroup_eq K' hK) (norm Ωˣ K' L' a) =
      normUnits E (extendScalars hEF)
        (unitsEquivOfForall L' (extendScalars hEF) (mem_extendScalars_iff_forall L' hEF hL) a) := by
  ext
  change _ = algebraMap E Ω ((normUnits E (extendScalars hEF) _ : Eˣ) : E)
  rw [coe_normUnits, ← coe_norm_eq_algebraMap_norm K' L' hEF hK hL a]
  rfl
end GroundTheory.LocalField
