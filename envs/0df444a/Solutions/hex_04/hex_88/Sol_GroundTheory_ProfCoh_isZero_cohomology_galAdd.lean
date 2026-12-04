-- Prove2me | solution 1 for GroundTheory.ProfCoh.isZero_cohomology_galAdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:59:55.937322+00:00
-- url     : https://prove2.me/submissions/cfcce54e-20a5-4cfa-accf-dc7ff2775b0b

import Mathlib
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_45.hex_49.Def_GroundTheory_ProfiniteCohomology_AdditiveHilbert
import Definitions.hex_69.hex_f3.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_UnitsInflationCochainsFHomApply
import Definitions.hex_57.hex_27.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_IsZeroGroupCohomologyQuotientToInvariantsGalAdd
import Theorems.hex_da.hex_21.Thm_GroundTheory_ProfCoh_isZero_cohomology_of_forall_isZero
import Theorems.hex_ed.hex_1b.Thm_GroundTheory_ProfCoh_isZero_groupCohomology_quotientToInvariants_galAdd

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
theorem _root_.solution {n : ℕ} (hn : n ≠ 0) : IsZero (cohomology (galAdd K L) n) :=
  isZero_cohomology_of_forall_isZero _ n fun U =>
    isZero_groupCohomology_quotientToInvariants_galAdd U hn
end GroundTheory.ProfCoh
