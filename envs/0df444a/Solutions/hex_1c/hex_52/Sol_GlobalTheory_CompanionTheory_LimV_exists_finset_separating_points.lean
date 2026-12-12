-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LimV.exists_finset_separating_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:22:04.13997+00:00
-- url     : https://prove2.me/submissions/7d4b6266-b2c9-45e7-93e8-f5364c14da1f

import Mathlib
import Definitions.hex_7c.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinStable
import Definitions.hex_2e.hex_3d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaH
import Definitions.hex_0c.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFiniteDeterminingSet
import Theorems.hex_5f.hex_01.Thm_Bl_CoprimeDirections_goal1
import Theorems.hex_6f.hex_44.Thm_Bl_DetMonotoneStarMulSelf_goal1
import Theorems.hex_06.hex_c3.Thm_Bl_DetNormLeProdRows_goal1
import Theorems.hex_88.hex_03.Thm_Bl_FirstBlockLemmaE_goal1
import Theorems.hex_18.hex_0c.Thm_Bl_FirstBlockLemmaH_goal1
import Theorems.hex_43.hex_c4.Thm_Bl_FirstBlockLemmaK_goal1
import Theorems.hex_63.hex_35.Thm_Bl_FirstLemmaH_goal1
import Theorems.hex_1c.hex_08.Thm_Bl_HermitianVanishing_goal1
import Theorems.hex_cb.hex_d3.Thm_Bl_IterateZero_goal1
import Theorems.hex_40.hex_06.Thm_Bl_NearbyExistence_goal1
import Theorems.hex_39.hex_9a.Thm_Bl_PlaneOverMembership_goal1
import Theorems.hex_d2.hex_db.Thm_Bl_PosDefOfRealQuadratic_goal1
import Theorems.hex_68.hex_b8.Thm_Bl_SecondBlockLemmaC_goal1
import Theorems.hex_78.hex_5d.Thm_Bl_SecondBlockLemmaG_goal1
import Theorems.hex_1f.hex_89.Thm_Bl_general_b_fact_alt_form_goal1
import Theorems.hex_9c.hex_0e.Thm_Bl_general_b_fact_bis_form_goal1
import Theorems.hex_a9.hex_24.Thm_Bl_general_b_fact_bis_other_goal1
import Theorems.hex_f6.hex_0f.Thm_Bl_general_b_fact_left_form_goal1
import Theorems.hex_2a.hex_79.Thm_Bl_general_b_fact_left_last_goal1
import Theorems.hex_f1.hex_ff.Thm_Bl_general_b_fact_left_more_goal1
import Theorems.hex_34.hex_a9.Thm_Bl_general_b_fact_rest_goal1
import Theorems.hex_56.hex_23.Thm_Bl_general_b_fact_right_ter_form_goal1
import Theorems.hex_a2.hex_e2.Thm_Bl_general_b_fact_right_variant_goal1
import Theorems.hex_44.hex_7d.Thm_Bl_general_b_fact_second_alt_goal1
import Theorems.hex_f8.hex_4a.Thm_Bl_general_b_fact_second_goal1
import Theorems.hex_de.hex_23.Thm_Bl_general_b_fact_second_last_goal1
import Theorems.hex_cd.hex_a6.Thm_Bl_general_b_fact_second_rest_goal1
import Theorems.hex_8d.hex_c5.Thm_Bl_general_b_fact_side_goal1
import Theorems.hex_b1.hex_e4.Thm_Bl_general_b_fact_tail_goal1
import Theorems.hex_0f.hex_9d.Thm_Bl_general_b_fact_ter_goal1
import Theorems.hex_32.hex_c5.Thm_Bl_general_b_fact_third_alt_goal1
import Theorems.hex_7d.hex_6d.Thm_Bl_general_b_fact_third_variant_goal1
import Theorems.hex_f6.hex_29.Thm_P2M_RH_P2M_Bl_general_b_fact________goal1_21b1a474250b_b320b26946e406da
import Theorems.hex_a5.hex_3e.Thm_P2M_Bl_general_b_fact_second_________goal1_6bfa6f8fec37
import Theorems.hex_27.hex_1d.Thm_P2M_Bl_general_b_fact_second_______goal1_d3261d09d138
import Theorems.hex_15.hex_df.Thm_P2M_Bl_general_b_fact_second______goal1_b283150bff17


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation GlobalTheory.CompanionTheory.LimV
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LimV
namespace GlobalTheory.CompanionTheory.LimV
theorem _root_.solution {A : Type} (W : Submodule ℂ (A → ℂ)) :
    FiniteDimensional ℂ W → ∃ S : Finset A, ∀ w ∈ W, (∀ a ∈ S, w a = 0) → w = 0 :=
  _root_.Bl.FirstLemmaH.goal1 W
end GlobalTheory.CompanionTheory.LimV
