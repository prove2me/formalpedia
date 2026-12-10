-- Prove2me | solution 1 for Formalism.L2.SG.Pf.CarrierXAll.parNumsE_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T06:07:28.385596+00:00
-- url     : https://prove2.me/submissions/7cab8db5-ecc7-474a-b4f3-62f52c86deef

import Mathlib
import Definitions.hex_1c.hex_96.Def_Formalism_HermitianCurvature_StatementSz
import Definitions.hex_b4.hex_bd.Def_Formalism_HermitianCurvature_StatementTop
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_92.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierDataBuiltOfCompactTest
import Definitions.hex_1a.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierTParNums
import Definitions.hex_dd.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierTTypes
import Definitions.hex_c7.hex_06.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_GridsRichITc
import Definitions.hex_82.hex_48.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PolynomialLeDecayThreshold
import Definitions.hex_ed.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CoefCCT
import Definitions.hex_9b.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarPinVt
import Definitions.hex_73.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierPropGram
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Definitions.hex_22.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SzHypOf
import Definitions.hex_f5.hex_5b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyCriticalLevelLowerBound
import Definitions.hex_2a.hex_53.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyFormalDegreeLowerBound
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Definitions.hex_ab.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierTTypesClosed
import Definitions.hex_71.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUniqGen
import Definitions.hex_d4.hex_e4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarPinVtPtSome
import Definitions.hex_9b.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarPinVtRZero
import Definitions.hex_6c.hex_f3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarPinVtLZero
import Definitions.hex_ea.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WeightDeterminantBlockEq
import Definitions.hex_05.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierXJoint
import Definitions.hex_77.hex_ae.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierXJointAt
import Definitions.hex_92.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierXCap
import Definitions.hex_e0.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EnergyCompactTestBound
import Definitions.hex_76.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CoefDecay
import Definitions.hex_86.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_Admissible
import Definitions.hex_55.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierInputExistsCompact
import Definitions.hex_49.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierPOfRepairedModel
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Definitions.hex_d9.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TLFinal
import Definitions.hex_6a.hex_91.Def_Formalism_HermitianCurvature_HeisenbergConjugationMeasurePreserving
import Definitions.hex_d0.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaCutoffLimit
import Definitions.hex_28.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RealInputsBuiltClosedForm
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_21.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierXAll
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_d8.hex_7a.Thm_Formalism_L2_SG_Pf_CarrierT_half_lt_int
import Theorems.hex_04.hex_51.Thm_Formalism_L2_SG_Pf_CarrierT_int_lt_half
import Theorems.hex_78.hex_e5.Thm_Formalism_L2_SG_Pf_SzHypOf_gOf_place
import Theorems.hex_6e.hex_39.Thm_Formalism_L2_SG_Pf_admitted_c1
import Theorems.hex_45.hex_42.Thm_Formalism_L2_SG_Pf_admitted_c2
import Theorems.hex_67.hex_2d.Thm_Formalism_L2_SG_Pf_admitted_c3
import Theorems.hex_74.hex_57.Thm_Formalism_L2_SG_Pf_admitted_c4
import Theorems.hex_20.hex_00.Thm_Formalism_L2_SG_RootPatterns_place
import Theorems.hex_5b.hex_5b.Thm_Formalism_MainNotions_BridgeLemma_cfg_u
import Theorems.hex_a5.hex_9d.Thm_Formalism_MainNotions_BridgeLemma_uOne_succ
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_04.hex_dc.Thm_Formalism_MainNotions_S_uOne_succ
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e6.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_c1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CarrierXAll
open Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.BaseOf Formalism.L2.SG.Pf.Built Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.CarrierT
attribute [local instance] Formalism.BasicNotions.Host.cmStar instCM
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) {θ : ℝ} (C : Choice X θ)
namespace Formalism.L2.SG.Pf.CarrierXAll
theorem _root_.solution (u u' : D.what₂.Word) (e : InfinitePlace D.host.E ≃ D.what₂.Tau) (de de' : ℕ → ℝ)
    (h5 : ∀ (w : D.what₂.Word) τ, ¬ IsTop D τ → uOne D w τ D.R.k = vOne D τ (D.R.k - 1) - 1 / 2)
    (hde : de = Formalism.MainNotions.BridgeLemma.deOf D u) (hde' : de' = Formalism.MainNotions.BridgeLemma.deOf D u') :
    ParNumsE (D := D) u u' e de de' := by
  intro v
  set τ := e (plE D v) with hτ
  have hu : ∀ (w : D.what₂.Word) (dw : ℕ → ℝ), dw = Formalism.MainNotions.BridgeLemma.deOf D w → ∀ i, 1 ≤ i → i ≤ D.R.k →
      ((Formalism.L2.SG.SpectralTiesReal.gOf D e).place (plE D v)).u dw i = uOne D w τ i := by
    intro w dw hdw i h1 h2
    rw [Formalism.L2.SG.Pf.SzHypOf.gOf_place, hdw]
    exact Formalism.MainNotions.BridgeLemma.cfg_u D w τ (h5 w τ) i h1 h2
  have hsucc : ∀ (w : D.what₂.Word) (j : ℕ) (hj : j < D.R.k), uOne D w τ (j + 1) = (((D.hcW w τ).u ⟨j, hj⟩ : ℚ) : ℝ) :=
    fun w j hj => Formalism.MainNotions.BridgeLemma.uOne_succ D w τ j hj
  have hk : (parE e u u' de de' v).k = D.R.k := rfl
  have hpu : ∀ i, 1 ≤ i → i ≤ D.R.k →
      (parE e u u' de de' v).u i = uOne D u τ i :=
    fun i h1 h2 => hu u de hde i h1 h2
  have hpu' : ∀ i, 1 ≤ i → i ≤ D.R.k →
      (parE e u u' de de' v).u' i = uOne D u' τ i :=
    fun i h1 h2 => hu u' de' hde' i h1 h2
  have hint : ∀ (w : D.what₂.Word) (i : ℕ), 1 ≤ i → i ≤ D.R.k → ∃ n : ℤ, uOne D w τ i - uOne D u τ 1 = n := by
    intro w i h1 h2
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [hsucc w j (by omega), show (1 : ℕ) = 0 + 1 from rfl, hsucc u 0 (by omega)]
    obtain ⟨z1, hz1⟩ := (D.hcW w τ).u_half ⟨j, by omega⟩
    obtain ⟨z2, hz2⟩ := (D.hcW u τ).u_half ⟨0, by omega⟩
    refine ⟨z1 - z2, ?_⟩
    rw [hz1, hz2]; push_cast; ring
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
    rw [hpu i h1 h2, hpu 1 le_rfl (by omega)]
    exact hint u i h1 h2
  · obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
    rw [hpu' i h1 h2, hpu 1 le_rfl (by omega)]
    exact hint u' i h1 h2
  · obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
    have hk1 : i + 1 ≤ D.R.k := by omega
    unfold Formalism.FourierDecayAlt.M.Par.lo Formalism.FourierDecayAlt.M.Par.hi
    rw [hpu (i + 1) (by omega) hk1, hpu i h1 (by omega), hpu' (i + 1) (by omega) hk1, hpu' i h1 (by omega)]
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [hsucc u (j + 1) (by omega), hsucc u j (by omega), hsucc u' (j + 1) (by omega), hsucc u' j (by omega)]
    have hvj : j < D.R.k - 1 := by omega
    set vv := (D.hcW u τ).v ⟨j, hvj⟩ with hvv
    have hvv' : (D.hcW u' τ).v ⟨j, hvj⟩ = vv := by rw [hvv, D.hcW_v, D.hcW_v]
    have hvi : ∃ z : ℤ, vv = z := (D.hcW u τ).v_int ⟨j, hvj⟩
    have a1 : (D.hcW u τ).u ⟨j + 1, by omega⟩ + 1 / 2 ≤ vv :=
      half_lt_int ((D.hcW u τ).u_half _) hvi ((D.hcW u τ).v_gt_u ⟨j, hvj⟩)
    have a2 : vv + 1 / 2 ≤ (D.hcW u τ).u ⟨j, by omega⟩ :=
      int_lt_half ((D.hcW u τ).u_half _) hvi ((D.hcW u τ).u_gt_v ⟨j, hvj⟩)
    have b1 : (D.hcW u' τ).u ⟨j + 1, by omega⟩ + 1 / 2 ≤ vv :=
      half_lt_int ((D.hcW u' τ).u_half _) hvi (hvv' ▸ (D.hcW u' τ).v_gt_u ⟨j, hvj⟩)
    have b2 : vv + 1 / 2 ≤ (D.hcW u' τ).u ⟨j, by omega⟩ :=
      int_lt_half ((D.hcW u' τ).u_half _) hvi (hvv' ▸ (D.hcW u' τ).u_gt_v ⟨j, hvj⟩)
    have c1 : (((D.hcW u τ).u ⟨j + 1, by omega⟩ : ℚ) : ℝ) + 1 / 2 ≤ (vv : ℝ) := by
      have h := (Rat.cast_le (K := ℝ)).mpr a1; push_cast at h; linarith
    have c2 : (vv : ℝ) + 1 / 2 ≤ (((D.hcW u τ).u ⟨j, by omega⟩ : ℚ) : ℝ) := by
      have h := (Rat.cast_le (K := ℝ)).mpr a2; push_cast at h; linarith
    have c3 : (((D.hcW u' τ).u ⟨j + 1, by omega⟩ : ℚ) : ℝ) + 1 / 2 ≤ (vv : ℝ) := by
      have h := (Rat.cast_le (K := ℝ)).mpr b1; push_cast at h; linarith
    have c4 : (vv : ℝ) + 1 / 2 ≤ (((D.hcW u' τ).u ⟨j, by omega⟩ : ℚ) : ℝ) := by
      have h := (Rat.cast_le (K := ℝ)).mpr b2; push_cast at h; linarith
    have := max_le (by linarith : (((D.hcW u τ).u ⟨j + 1, by omega⟩ : ℚ) : ℝ) ≤ (vv : ℝ) - 1 / 2)
      (by linarith : (((D.hcW u' τ).u ⟨j + 1, by omega⟩ : ℚ) : ℝ) ≤ (vv : ℝ) - 1 / 2)
    have := le_min (by linarith : (vv : ℝ) + 1 / 2 ≤ (((D.hcW u τ).u ⟨j, by omega⟩ : ℚ) : ℝ))
      (by linarith : (vv : ℝ) + 1 / 2 ≤ (((D.hcW u' τ).u ⟨j, by omega⟩ : ℚ) : ℝ))
    linarith
end Formalism.L2.SG.Pf.CarrierXAll
