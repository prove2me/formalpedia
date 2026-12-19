-- Prove2me | solution 1 for GlobalTheory.ExpTie.Lift.wts_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T07:29:18.829381+00:00
-- url     : https://prove2.me/submissions/7eb1c57d-423f-4356-846b-4ce663bb57df

import Mathlib
import Definitions.hex_23.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftWeightCombinatorialDataULeUZero
import Definitions.hex_32.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LambdaPrimeAllPointsStatement
import Definitions.hex_72.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParameterLargeAllPointsBoundStatement
import Definitions.hex_2a.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftWeightRhoEntryValuesStatement
import Definitions.hex_b1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftWeightRhoBlockConstantCentredStatement
import Definitions.hex_35.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftWeightRhoWindowContainsCloudStatement
import Definitions.hex_d7.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftWeightRhoLowsDistanceBoundsStatement
import Definitions.hex_4a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftWeightRhoThickPlaceCentreWindowStatement
import Definitions.hex_3b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftWeightRhoNonThickPlaceCentreWidthStatement
import Definitions.hex_2f.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftWeightRhoEntriesLeFloorHeightStatement
import Definitions.hex_68.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightLambdaShiftNonneg
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_48.hex_d0.Thm_Formalism_DivisionValues_W5_anti
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_6f.hex_9a.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Dom_anti
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_f3.hex_34.Thm_GlobalTheory_ExpTie_Lift_T2_card
import Theorems.hex_ad.hex_11.Thm_GlobalTheory_ExpTie_Lift_U_nonneg
import Theorems.hex_b1.hex_22.Thm_GlobalTheory_ExpTie_Lift_anti
import Theorems.hex_dc.hex_78.Thm_GlobalTheory_ExpTie_Lift_lamT_of_lt
import Theorems.hex_5c.hex_35.Thm_GlobalTheory_ExpTie_atPts_and
import Theorems.hex_6a.hex_28.Thm_GlobalTheory_ExpTie_atPts_imp
import Theorems.hex_ce.hex_e3.Thm_GlobalTheory_T_lambda_prime_all_points
import Theorems.hex_e8.hex_2f.Thm_GlobalTheory_T_liftWeightRho_block_constant_centred
import Theorems.hex_fe.hex_c6.Thm_GlobalTheory_T_liftWeightRho_entries_le_floor_height
import Theorems.hex_c7.hex_b7.Thm_GlobalTheory_T_liftWeightRho_entryValues
import Theorems.hex_28.hex_00.Thm_GlobalTheory_T_liftWeightRho_lows_distance_bounds
import Theorems.hex_e4.hex_55.Thm_GlobalTheory_T_liftWeightRho_nonThickPlace_centre_width
import Theorems.hex_0e.hex_b1.Thm_GlobalTheory_T_liftWeightRho_thickPlace_centre_window
import Theorems.hex_cc.hex_25.Thm_GlobalTheory_T_liftWeightRho_window_contains_cloud
import Theorems.hex_20.hex_2e.Thm_GlobalTheory_T_parameter_large_all_points_bound
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpTie
open GlobalTheory GlobalTheory.ExpTie GlobalTheory.ExpTie.Lift
open Formalism.IndefR.Bridge
namespace GlobalTheory.ExpTie.Lift
theorem _root_.solution : GlobalTheory.BigOn.AtPts fun Fm x _ i _ => ∀ j : Fin (Fm.D x i).R.m, ∃ W : Formalism.CohomologicalDescent.ShortWeightBounds.Wts (Fm.D x i).what₂.Tau, W.Ok (GlobalTheory.ExpTie.parOf (Fm.L x i) j) ∧
    (∀ τ, ∃ c : ℤ, ∀ a : Fin (Formalism.IndefR.Links.Vc (Fm.D x i) j).rank,
      (W.lam τ a : ℤ) = (Formalism.IndefR.Bridge.lamLdef (D := Fm.D x i) (Formalism.IndefR.Links.Vc (Fm.D x i) j).rank ((j : ℕ) + 1) τ).w a + c) ∧
    (∀ τ a, a < (GlobalTheory.ExpTie.parOf (Fm.L x i) j).Nr → 0 ≤ W.U (GlobalTheory.ExpTie.parOf (Fm.L x i) j) τ a ∧ W.U (GlobalTheory.ExpTie.parOf (Fm.L x i) j) τ a ≤ (Formalism.CohomologicalDescent.ShortWeightBounds.h0 (GlobalTheory.ExpTie.parOf (Fm.L x i) j) : ℤ)) ∧
    W.T2.card ≤ (Fm.D x i).host.T2.card ∧ W.Sp = Formalism.MainNotions.JumpSetsAlt.excSet (Fm.D x i) := by
  refine GlobalTheory.ExpTie.atPts_imp (GlobalTheory.ExpTie.atPts_and GlobalTheory.T.lambda_prime_all_points GlobalTheory.T.parameter_large_all_points_bound) ?_
  intro eps Fm x hx i p hp j
  obtain ⟨hF, hLg⟩ := hp
  have hv : ∀ τ, ValsAt (Fm.L x i) j τ := fun τ => GlobalTheory.T.liftWeightRho_entryValues (Fm.L x i) j τ (hF j τ)
  refine ⟨wts (Fm.L x i) j, ⟨anti _ j, what₂ _ j, fun τ => (GlobalTheory.T.liftWeightRho_block_constant_centred (Fm.L x i) j τ (hv τ)).1, fun τ => (GlobalTheory.T.liftWeightRho_block_constant_centred (Fm.L x i) j τ (hv τ)).2,
    fun τ => (GlobalTheory.T.liftWeightRho_window_contains_cloud (Fm.L x i) j τ (hv τ)).1, fun τ => (GlobalTheory.T.liftWeightRho_window_contains_cloud (Fm.L x i) j τ (hv τ)).2,
    fun τ => GlobalTheory.T.liftWeightRho_lows_distance_bounds (Fm.L x i) (Fm.params x hx i) j τ (hv τ), fun τ h => GlobalTheory.T.liftWeightRho_thickPlace_centre_window (Fm.L x i) j τ (hv τ) h,
    fun τ h => GlobalTheory.T.liftWeightRho_nonThickPlace_centre_width (Fm.L x i) (Fm.params x hx i) j τ (hv τ) h⟩, fun τ => ⟨-(lamL j τ).detShift, fun a => ?_⟩,
    fun τ a ha => ⟨U_nonneg _ j τ a ha, GlobalTheory.T.liftWeightRho_entries_le_floor_height (Fm.L x i) (Fm.params x hx i) j τ (hLg j) (hv τ) a ha⟩, T2_card _ j, rfl⟩
  have := lamT_of_lt j τ a a.2
  show (lamT j τ a : ℤ) = _
  rw [this]
  ring
end GlobalTheory.ExpTie.Lift
