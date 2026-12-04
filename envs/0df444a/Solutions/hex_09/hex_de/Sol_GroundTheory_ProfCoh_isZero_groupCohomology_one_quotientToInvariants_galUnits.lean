-- Prove2me | solution 1 for GroundTheory.ProfCoh.isZero_groupCohomology_one_quotientToInvariants_galUnits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:38:10.881713+00:00
-- url     : https://prove2.me/submissions/c103d24f-fe26-4f09-b898-96f76f9f5028

import Mathlib
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_45.hex_49.Def_GroundTheory_ProfiniteCohomology_AdditiveHilbert
import Definitions.hex_69.hex_f3.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_UnitsInflationCochainsFHomApply
import Definitions.hex_57.hex_27.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_IsZeroGroupCohomologyQuotientToInvariantsGalAdd
import Theorems.hex_4d.hex_58.Thm_GroundTheory_ProfCoh_isZero_groupCohomology_one_galUnits
import Theorems.hex_6d.hex_f7.Thm_GroundTheory_GroupCoh_TateAcyclic_of_iso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory CategoryTheory.Limits groupCohomology IntermediateField
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
variable [IsGalois K L]
namespace GroundTheory.ProfCoh
theorem _root_.solution
    (U : OpenNormalSubgroup Gal(L/K)) :
    IsZero (groupCohomology ((galUnits.{u} K L).quotientToInvariants (U : Subgroup Gal(L/K))) 1) :=
  (isZero_groupCohomology_one_galUnits K (fixedField (U : Subgroup Gal(L/K)))).of_iso
    (groupCohomologyQuotientGalUnitsIso U 1)
end GroundTheory.ProfCoh
