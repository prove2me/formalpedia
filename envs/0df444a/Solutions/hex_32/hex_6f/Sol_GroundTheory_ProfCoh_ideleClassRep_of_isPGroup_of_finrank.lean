-- Prove2me | solution 1 for GroundTheory.ProfCoh.ideleClassRep_of_isPGroup_of_finrank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:57:49.582973+00:00
-- url     : https://prove2.me/submissions/04df54a1-f3f2-4d81-83af-fa62b4addebd

import Mathlib
import Definitions.hex_83.hex_02.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LevelCyclic
import Definitions.hex_43.hex_4d.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderInfRes
import Definitions.hex_b7.hex_5b.Def_GroundTheory_GlobalFields_IdeleClassGroup_IdeleClassEquivIdeleClassMapOfComm
import Definitions.hex_f3.hex_e4.Def_GroundTheory_TateCohomology_InfRes
import Definitions.hex_59.hex_72.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LevelTower
import Theorems.hex_b9.hex_ab.Thm_GroundTheory_ProfCoh_isZero_groupCohomology_one_ideleClassRep_of_tower
import Theorems.hex_13.hex_fb.Thm_GroundTheory_ProfCoh_natCard_groupCohomology_two_ideleClassRep_dvd_of_tower
import Theorems.hex_93.hex_82.Thm_GroundTheory_ProfCoh_exists_normal_ne_bot_ne_top_of_not_isCyclic
import Theorems.hex_17.hex_5f.Thm_GroundTheory_ProfCoh_isZero_groupCohomology_one_ideleClassRep_of_isCyclic
import Theorems.hex_da.hex_05.Thm_GroundTheory_ProfCoh_natCard_groupCohomology_two_ideleClassRep_of_isCyclic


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
namespace GroundTheory.ProfCoh
theorem _root_.solution (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
      [IsGalois K L], IsPGroup p Gal(L/K) → finrank K L = n →
      IsZero (groupCohomology (ideleClassRep K L) 1) ∧
        Nat.card (groupCohomology (ideleClassRep K L) 2) ∣ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro K L _ _ _ _ _ _ hp hn
  subst hn
  by_cases hcyc : IsCyclic Gal(L/K)
  · exact ⟨isZero_groupCohomology_one_ideleClassRep_of_isCyclic,
      natCard_groupCohomology_two_ideleClassRep_of_isCyclic.dvd⟩
  have : Group.IsNilpotent Gal(L/K) := hp.isNilpotent
  obtain ⟨N, hN, hbot, htop⟩ := exists_normal_ne_bot_ne_top_of_not_isCyclic hcyc
  have hpos : 0 < finrank K (fixedField N) := Module.finrank_pos
  have hLE : finrank (fixedField N) L = Nat.card N := finrank_fixedField_eq_card N
  have hmul := Module.finrank_mul_finrank K (fixedField N) L
  have hcardG : Nat.card Gal(L/K) = finrank K L := IsGalois.card_aut_eq_finrank K L
  have hNlt : Nat.card N < finrank K L := by
    rw [← hcardG]
    exact lt_of_le_of_ne (Subgroup.card_le_card_group N)
      fun h => htop ((Subgroup.card_eq_iff_eq_top N).1 h)
  have hN1 : 1 < Nat.card N := (Subgroup.one_lt_card_iff_ne_bot N).2 hbot
  have hpL : IsPGroup p Gal(L/fixedField N) :=
    (hp.to_subgroup N).of_equiv (subgroupEquivGalFixedField N)
  have hpE : IsPGroup p Gal(fixedField N/K) :=
    hp.of_surjective (AlgEquiv.restrictNormalHom (fixedField N))
      (AlgEquiv.restrictNormalHom_surjective L)
  obtain ⟨hL1, hL2⟩ := ih _ (by rw [hLE]; exact hNlt) (fixedField N) L hpL rfl
  obtain ⟨hE1, hE2⟩ := ih _ (by rw [← hmul, hLE]; exact lt_mul_right hpos hN1) K (fixedField N)
    hpE rfl
  exact ⟨isZero_groupCohomology_one_ideleClassRep_of_tower hE1 hL1,
    natCard_groupCohomology_two_ideleClassRep_dvd_of_tower hL1 hL2 hE2⟩
end GroundTheory.ProfCoh
