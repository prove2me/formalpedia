-- Prove2me | solution 1 for GroundTheory.ProfCoh.natCard_groupCohomology_two_ideleClassRep_dvd_of_tower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:31:28.011564+00:00
-- url     : https://prove2.me/submissions/5426b330-73d6-438c-88a5-b86bf7e79f12

import Mathlib
import Definitions.hex_83.hex_02.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LevelCyclic
import Definitions.hex_43.hex_4d.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderInfRes
import Definitions.hex_b7.hex_5b.Def_GroundTheory_GlobalFields_IdeleClassGroup_IdeleClassEquivIdeleClassMapOfComm
import Definitions.hex_f3.hex_e4.Def_GroundTheory_TateCohomology_InfRes
import Definitions.hex_59.hex_72.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LevelTower
import Theorems.hex_9f.hex_40.Thm_GroundTheory_ProfCoh_isZero_groupCohomology_one_classFixing
import Theorems.hex_f0.hex_88.Thm_GroundTheory_GroupCoh_inflation_two_injective
import Theorems.hex_b0.hex_36.Thm_GroundTheory_GroupCoh_range_inflation_two_eq_ker_restriction
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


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
open CategoryTheory CategoryTheory.Limits GroundTheory.Global NumberField Module IntermediateField
variable (K F M : Type) [Field K] [NumberField K] [Field F] [NumberField F] [Field M]
  [NumberField M] [Algebra K F] [Algebra K M] [Algebra F M] [IsScalarTower K F M]
variable [Normal K F] [IsGalois K M]
variable {K F M}
namespace GroundTheory.ProfCoh
theorem _root_.solution
    (hM1 : IsZero (groupCohomology (ideleClassRep F M) 1))
    (hM2 : Nat.card (groupCohomology (ideleClassRep F M) 2) ∣ finrank F M)
    (hF2 : Nat.card (groupCohomology (ideleClassRep K F) 2) ∣ finrank K F) :
    Nat.card (groupCohomology (ideleClassRep K M) 2) ∣ finrank K M := by
  have h1 := isZero_groupCohomology_one_classFixing K F M hM1
  have hinj := GroundTheory.GroupCoh.inflation_two_injective (A := ideleClassRep K M)
    (S := galFixing K F M) h1
  have hex := GroundTheory.GroupCoh.range_inflation_two_eq_ker_restriction (A := ideleClassRep K M)
    (S := galFixing K F M) h1
  set res := (GroundTheory.GroupCoh.restriction (ideleClassRep K M) (galFixing K F M) 2).hom
  set infl := (GroundTheory.GroupCoh.inflation (ideleClassRep K M) (galFixing K F M) 2).hom

  have hcard : Nat.card (groupCohomology (ideleClassRep K M) 2) =
      Nat.card (LinearMap.range res) * Nat.card (LinearMap.ker res) := by
    rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.ker res),
      Nat.card_congr (LinearMap.quotKerEquivRange res).toEquiv, mul_comm]

  have hker : Nat.card (LinearMap.ker res) =
      Nat.card (groupCohomology (ideleClassRep K F) 2) := by
    rw [← hex, ← Nat.card_congr (LinearEquiv.ofInjective infl hinj).toEquiv]
    exact (Nat.card_congr (classQuotientCohomologyIso K F M 2).toLinearEquiv.toEquiv).symm

  have hrange : Nat.card (LinearMap.range res) ∣
      Nat.card (groupCohomology (ideleClassRep F M) 2) := by
    rw [Nat.card_congr (classFixingCohomologyIso K F M 2).toLinearEquiv.toEquiv]
    exact AddSubgroup.card_addSubgroup_dvd_card (LinearMap.range res).toAddSubgroup
  rw [hcard, hker, ← Module.finrank_mul_finrank K F M, mul_comm (finrank K F)]
  exact Nat.mul_dvd_mul (hrange.trans hM2) hF2
end GroundTheory.ProfCoh
