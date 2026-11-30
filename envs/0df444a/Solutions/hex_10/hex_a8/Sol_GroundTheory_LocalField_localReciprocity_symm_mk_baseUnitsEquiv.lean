-- Prove2me | solution 1 for GroundTheory.LocalField.localReciprocity_symm_mk_baseUnitsEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:01:06.007117+00:00
-- url     : https://prove2.me/submissions/093f3778-c2cd-48c3-9b0a-0b57972983b9

import Mathlib
import Definitions.hex_24.hex_44.Def_GroundTheory_LocalFields_LocalAxiom
import Definitions.hex_94.hex_b1.Def_GroundTheory_LocalFields_LocalReciprocityLimitAbstract
import Definitions.hex_ea.hex_7c.Def_GroundTheory_LocalFields_LocalReciprocityFinite
import Theorems.hex_2c.hex_d9.Thm_GroundTheory_LocalField_transportReciprocity_symm_mk
import Theorems.hex_bc.hex_e9.Thm_GroundTheory_LocalField_isDiscreteModule_units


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
  (L : IntermediateField K Ω) [FiniteDimensional K L] [IsGalois K L]
namespace GroundTheory.LocalField
theorem _root_.solution
    (a : fixedModule Ωˣ ((⊤ : OpenSubgroup (Ω ≃ₐ[K] Ω)) : Subgroup (Ω ≃ₐ[K] Ω))) :
    haveI := isDiscreteModule_units (K := K) (Ω := Ω)
    (localReciprocity L).symm (baseUnitsEquiv a : Kˣ ⧸ (normUnits K L).range) =
      (baseQuotientEquiv L).abelianizationCongr
        (((localClassFieldData K Ω).reciprocityAbEquiv (le_top : fixingOpenSubgroup L ≤ ⊤)
          (classFieldAxiom_units K Ω)).symm (a : tateZero Ωˣ _ _)) :=
  transportReciprocity_symm_mk _ _ _ _ _ a
end GroundTheory.LocalField
