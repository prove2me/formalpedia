-- Prove2me | solution 1 for GroundTheory.ProfCoh.natCard_le_of_unitsInfl_comp_unitsRes_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:20:11.595121+00:00
-- url     : https://prove2.me/submissions/90f5fe4b-5764-454e-a003-3b4afadd1c84

import Mathlib
import Definitions.hex_c5.hex_29.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderBound
import Definitions.hex_f3.hex_e4.Def_GroundTheory_TateCohomology_InfRes
import Definitions.hex_43.hex_4d.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderInfRes
import Theorems.hex_f4.hex_ca.Thm_GroundTheory_ProfCoh_unitsInfl_two_injective
import Theorems.hex_96.hex_36.Thm_GroundTheory_ProfCoh_range_unitsInfl_two_eq_ker_unitsRes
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
variable (K E F M : Type u) [Field K] [Field E] [Field F] [Field M] [Algebra K E] [Algebra K F]
  [Algebra K M] [Algebra E M] [Algebra F M] [IsScalarTower K E M] [IsScalarTower K F M]
  [Normal K E] [Normal K F] [FiniteDimensional K M] [IsGalois K M]
namespace GroundTheory.ProfCoh
theorem _root_.solution
    (h : unitsInfl K E M 2 ≫ unitsRes K F M 2 = 0)
    [Finite (groupCohomology (galUnits.{u} K F) 2)] :
    Nat.card (groupCohomology (galUnits.{u} K E) 2) ≤
      Nat.card (groupCohomology (galUnits.{u} K F) 2) := by
  have hmem : ∀ y, (unitsInfl K E M 2).hom y ∈ LinearMap.range (unitsInfl K F M 2).hom := by
    intro y
    rw [range_unitsInfl_two_eq_ker_unitsRes, LinearMap.mem_ker]
    exact congrArg (fun φ => φ.hom y) h
  choose g hg using hmem
  refine Nat.card_le_card_of_injective g fun y y' hyy' => ?_
  apply unitsInfl_two_injective K E M
  rw [← hg y, ← hg y', hyy']
end GroundTheory.ProfCoh
