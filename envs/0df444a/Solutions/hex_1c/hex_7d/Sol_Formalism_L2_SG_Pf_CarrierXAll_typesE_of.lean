-- Prove2me | solution 1 for Formalism.L2.SG.Pf.CarrierXAll.typesE_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T06:07:38.782477+00:00
-- url     : https://prove2.me/submissions/d74595a3-0c57-4b70-9673-f7b175c201c7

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
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_a9.hex_bd.Thm_Formalism_L2_SG_Pf_CarrierT_isType_of_hc
import Theorems.hex_7a.hex_0d.Thm_Formalism_L2_SG_Pf_FinLeviPf_SA_symm
import Theorems.hex_78.hex_e5.Thm_Formalism_L2_SG_Pf_SzHypOf_gOf_place
import Theorems.hex_20.hex_00.Thm_Formalism_L2_SG_RootPatterns_place
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_5b.hex_5b.Thm_Formalism_MainNotions_BridgeLemma_cfg_u
import Theorems.hex_a5.hex_9d.Thm_Formalism_MainNotions_BridgeLemma_uOne_succ
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_04.hex_dc.Thm_Formalism_MainNotions_S_uOne_succ
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747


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
theorem _root_.solution (hcap : CapFromHC) (u u' : D.what₂.Word) (e : InfinitePlace D.host.E ≃ D.what₂.Tau) (de de' : ℕ → ℝ)
    (h5 : ∀ (w : D.what₂.Word) τ, ¬ IsTop D τ → uOne D w τ D.R.k = vOne D τ (D.R.k - 1) - 1 / 2)
    (hde : de = Formalism.MainNotions.BridgeLemma.deOf D u) (hde' : de' = Formalism.MainNotions.BridgeLemma.deOf D u') :
    TypesE X C u u' e de de' := by
  intro v
  set τ := e (plE D v) with hτ
  have hpl : X.pl (tauE X e v) = τ := by
    show X.pl (X.pl.symm (e (plE D v))) = _
    rw [Equiv.apply_symm_apply]
  have hu : ∀ (w : D.what₂.Word) (dw : ℕ → ℝ), dw = Formalism.MainNotions.BridgeLemma.deOf D w → ∀ i ∈ Finset.Icc 1 D.R.k,
      ((Formalism.L2.SG.SpectralTiesReal.gOf D e).place (plE D v)).u dw i =
        if h : i - 1 < D.R.k then (((D.hcW w (X.pl (tauE X e v))).u ⟨i - 1, h⟩ : ℚ) : ℝ) else 0 := by
    intro w dw hdw i hi
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
    rw [Formalism.L2.SG.Pf.SzHypOf.gOf_place, hdw, Formalism.MainNotions.BridgeLemma.cfg_u D w τ (h5 w τ) i h1 h2,
      dif_pos (by omega : i - 1 < D.R.k), hpl]
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [Formalism.MainNotions.BridgeLemma.uOne_succ D w τ j (by omega)]
    rfl
  have hb := towersOf_base X C u u' e v
  constructor
  · show Formalism.FourierDecayAlt.Q.IsType D.R.k D.R.rS (towersOf X C u u' e v).base.z (towersOf X C u u' e v).base.π _
    rw [hb]
    exact isType_of_hc hcap (zc_spec X C u _).1 (zc_pos X C u _) (πc_type X C u _) (πc_rep X C u _) _
      (hu u de hde)
  · show Formalism.FourierDecayAlt.Q.IsType D.R.k D.R.rS (towersOf X C u u' e v).base.z' (towersOf X C u u' e v).base.π' _
    rw [hb]
    exact isType_of_hc hcap (zc_spec X C u' _).1 (zc_pos X C u' _) (πc_type X C u' _) (πc_rep X C u' _) _
      (hu u' de' hde')
end Formalism.L2.SG.Pf.CarrierXAll
