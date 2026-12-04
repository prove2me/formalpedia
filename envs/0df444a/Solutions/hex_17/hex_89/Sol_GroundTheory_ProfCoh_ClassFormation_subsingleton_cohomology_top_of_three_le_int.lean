-- Prove2me | solution 1 for GroundTheory.ProfCoh.ClassFormation.subsingleton_cohomology_top_of_three_le_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:32:08.375012+00:00
-- url     : https://prove2.me/submissions/21f46024-115c-438a-8d51-12b1fd954562

import Mathlib
import Definitions.hex_e5.hex_25.Def_GroundTheory_ProfiniteCohomology_ClassFormations_HighFinite
import Definitions.hex_72.hex_6f.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_FormationThree
import Definitions.hex_29.hex_e6.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolDefs
import Definitions.hex_97.hex_cf.Def_GroundTheory_ProfiniteCohomology_CupProducts_GroupCohomology
import Definitions.hex_c9.hex_9f.Def_GroundTheory_ProfiniteCohomology_ClassFormations_SubsingletonCohomologyTopOfThreeLeInt
import Theorems.hex_d9.hex_f5.Thm_GroundTheory_ProfCoh_subsingleton_cohomology_of_top
import Theorems.hex_50.hex_66.Thm_GroundTheory_ProfCoh_ClassFormation_subsingleton_cohomology_of_three_le_int
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c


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
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits MonoidalCategory groupCohomology
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]
variable {C : Rep.{0} ℤ G} [IsDiscreteRep C] (F : ClassFormation C)
include F
namespace GroundTheory.ProfCoh
namespace ClassFormation
theorem _root_.solution {r : ℕ} (hr : 3 ≤ r) :
    Subsingleton (cohomology C r) :=
  subsingleton_cohomology_of_top C r (F.subsingleton_cohomology_of_three_le_int ⊤ hr)
end ClassFormation
end GroundTheory.ProfCoh
