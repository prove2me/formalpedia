-- Prove2me | solution 1 for GroundTheory.ProfCoh.isZero_groupCohomology_one_galFixing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:12:55.128818+00:00
-- url     : https://prove2.me/submissions/45638103-a719-4e10-84bb-99d3729b955c

import Mathlib
import Definitions.hex_c5.hex_29.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderBound
import Definitions.hex_f3.hex_e4.Def_GroundTheory_TateCohomology_InfRes
import Definitions.hex_43.hex_4d.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderInfRes
import Theorems.hex_6d.hex_f7.Thm_GroundTheory_GroupCoh_TateAcyclic_of_iso
import Theorems.hex_4d.hex_58.Thm_GroundTheory_ProfCoh_isZero_groupCohomology_one_galUnits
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
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory CategoryTheory.Limits
universe u
variable (K F M : Type u) [Field K] [Field F] [Field M] [Algebra K F] [Algebra K M] [Algebra F M]
  [IsScalarTower K F M]
variable [Normal K F]
variable [FiniteDimensional K M] [IsGalois K M]
omit [IsGalois K M]
namespace GroundTheory.ProfCoh
theorem _root_.solution :
    IsZero (groupCohomology (Rep.res (galFixing K F M).subtype (galUnits.{u} K M)) 1) := by
  have : FiniteDimensional F M := Module.Finite.of_restrictScalars_finite K F M
  exact (isZero_groupCohomology_one_galUnits F M).of_iso (galFixingCohomologyIso K F M 1).symm
end GroundTheory.ProfCoh
