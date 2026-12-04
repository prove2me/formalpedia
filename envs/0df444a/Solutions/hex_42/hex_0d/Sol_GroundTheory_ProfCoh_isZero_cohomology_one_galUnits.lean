-- Prove2me | solution 1 for GroundTheory.ProfCoh.isZero_cohomology_one_galUnits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:00:32.825198+00:00
-- url     : https://prove2.me/submissions/b5223c41-32b3-423e-961e-54e0937f31a0

import Mathlib
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_45.hex_49.Def_GroundTheory_ProfiniteCohomology_AdditiveHilbert
import Definitions.hex_69.hex_f3.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_UnitsInflationCochainsFHomApply
import Definitions.hex_57.hex_27.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_IsZeroGroupCohomologyQuotientToInvariantsGalAdd
import Theorems.hex_da.hex_21.Thm_GroundTheory_ProfCoh_isZero_cohomology_of_forall_isZero
import Theorems.hex_09.hex_de.Thm_GroundTheory_ProfCoh_isZero_groupCohomology_one_quotientToInvariants_galUnits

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
theorem _root_.solution : IsZero (cohomology (galUnits.{u} K L) 1) :=
  isZero_cohomology_of_forall_isZero _ 1 isZero_groupCohomology_one_quotientToInvariants_galUnits
end GroundTheory.ProfCoh
