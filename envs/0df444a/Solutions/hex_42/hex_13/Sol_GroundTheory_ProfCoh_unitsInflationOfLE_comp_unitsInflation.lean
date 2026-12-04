-- Prove2me | solution 1 for GroundTheory.ProfCoh.unitsInflationOfLE_comp_unitsInflation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:59:57.656025+00:00
-- url     : https://prove2.me/submissions/5cea0c2f-38c2-4008-b9ad-ab8a4c7eb3df

import Mathlib
import Definitions.hex_f3.hex_e4.Def_GroundTheory_TateCohomology_InfRes
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_1f.hex_35.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Brauer
import Definitions.hex_57.hex_27.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_IsZeroGroupCohomologyQuotientToInvariantsGalAdd
import Definitions.hex_d1.hex_2e.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_BrauerInflationDefs
import Definitions.hex_77.hex_ec.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_BrauerInflation
import Theorems.hex_64.hex_5e.Thm_GroundTheory_ProfCoh_cochainsMap_galRestrictOfLE_comp_unitsInflationCochains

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
open CategoryTheory Limits groupCohomology IntermediateField
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] {E F : IntermediateField K L}
  (h : E ≤ F)
variable [IsGalois K L]
namespace GroundTheory.ProfCoh
theorem _root_.solution [FiniteDimensional K E] [Normal K E]
    [FiniteDimensional K F] [Normal K F] (n : ℕ) :
    unitsInflationOfLE h n ≫ unitsInflation F n = unitsInflation E n := by
  unfold unitsInflationOfLE unitsInflation groupCohomology.map
  refine (HomologicalComplex.homologyMap_comp _ _ n).symm.trans ?_
  rw [cochainsMap_galRestrictOfLE_comp_unitsInflationCochains]
end GroundTheory.ProfCoh
