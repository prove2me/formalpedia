-- Prove2me | solution 1 for GroundTheory.ProfCoh.natCard_groupCohomology_two_galUnits_dvd_of_finrank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:20:34.82472+00:00
-- url     : https://prove2.me/submissions/c4cdd1ee-5180-4970-b865-6f50e01e6b1f

import Mathlib
import Definitions.hex_f8.hex_b2.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderCyclic
import Definitions.hex_f3.hex_e4.Def_GroundTheory_TateCohomology_InfRes
import Definitions.hex_9a.hex_d9.Def_GroundTheory_LocalFields_RamificationStructure
import Definitions.hex_95.hex_b6.Def_GroundTheory_LocalFields_IntermediateField
import Definitions.hex_c5.hex_29.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderBound
import Theorems.hex_8c.hex_8c.Thm_GroundTheory_ProfCoh_natCard_groupCohomology_two_galUnits_dvd_of_normal
import Theorems.hex_93.hex_82.Thm_GroundTheory_ProfCoh_exists_normal_ne_bot_ne_top_of_not_isCyclic
import Theorems.hex_19.hex_27.Thm_GroundTheory_LocalField_isSolvable_algEquiv
import Theorems.hex_1c.hex_be.Thm_GroundTheory_ProfCoh_natCard_groupCohomology_two_galUnits_of_isCyclic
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
open CategoryTheory CategoryTheory.Limits IntermediateField
universe u
namespace GroundTheory.ProfCoh
theorem _root_.solution (n : ℕ) :
    ∀ (K L : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
      [IsNonarchimedeanLocalField K]
      [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
      [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsGalois K L],
      Module.finrank K L = n → Nat.card (groupCohomology (galUnits.{u} K L) 2) ∣ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro K L _ _ _ _ _ _ _ _ _ _ _ _ hn
  subst hn
  by_cases hcyc : IsCyclic Gal(L/K)
  · exact (natCard_groupCohomology_two_galUnits_of_isCyclic (K := K) (L := L)).dvd
  have := GroundTheory.LocalField.isSolvable_algEquiv (K := K) (L := L)
  obtain ⟨N, hN, hbot, htop⟩ := exists_normal_ne_bot_ne_top_of_not_isCyclic hcyc
  have hpos : 0 < Module.finrank K (fixedField N) := Module.finrank_pos
  have hLE : Module.finrank (fixedField N) L = Nat.card N := finrank_fixedField_eq_card N
  have hmul := Module.finrank_mul_finrank K (fixedField N) L
  have hcardG : Nat.card Gal(L/K) = Module.finrank K L := IsGalois.card_aut_eq_finrank K L
  have hNlt : Nat.card N < Module.finrank K L := by
    rw [← hcardG]
    exact lt_of_le_of_ne (Subgroup.card_le_card_group N)
      fun h => htop ((Subgroup.card_eq_iff_eq_top N).1 h)
  have hN1 : 1 < Nat.card N := (Subgroup.one_lt_card_iff_ne_bot N).2 hbot
  apply natCard_groupCohomology_two_galUnits_dvd_of_normal N
  · exact ih _ (by rw [hLE]; exact hNlt) (fixedField N) L rfl
  · refine ih _ ?_ K (fixedField N) rfl
    rw [← hmul, hLE]
    exact lt_mul_right hpos hN1
end GroundTheory.ProfCoh
