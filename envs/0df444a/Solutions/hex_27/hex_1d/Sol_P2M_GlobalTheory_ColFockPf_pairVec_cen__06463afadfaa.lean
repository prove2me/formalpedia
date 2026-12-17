-- Prove2me | solution 1 for P2M_GlobalTheory_ColFockPf_pairVec_cen__06463afadfaa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:32:39.755485+00:00
-- url     : https://prove2.me/submissions/e1c1e317-291e-4eb1-9746-90b554021e5c

import Mathlib
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_01.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowTestDefinitePeriodChangeOfMeasures
import Definitions.hex_ed.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasInfExpAttChrMu
import Definitions.hex_c0.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselColumnScalarFunctionContinuousLeftInvariant
import Definitions.hex_a2.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KerFockMovedReal
import Definitions.hex_5d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleLiftReductionToFockVectorsUniform
import Definitions.hex_9b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawWeilBiActionCommutes
import Definitions.hex_bf.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CentralEigenThetaIsFockVectorBoundedDegree
import Definitions.hex_dc.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OmZeroRat
import Definitions.hex_9c.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RealCentreActsByCharacterOnIsotypicSlices
import Definitions.hex_d4.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationCommFockPolynomialVectors
import Definitions.hex_51.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SetIntegralFundamentalDomainRightTranslateInvari
import Definitions.hex_c2.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContAutRapidDecBoundedIntegrable
import Definitions.hex_39.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RealComponentCentralDefiniteUnitaryEqUnitScalar
import Definitions.hex_6f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmHostImaginaryGeneratorNeZero
import Definitions.hex_e5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientSpaceEndomorphismScalarSchur
import Definitions.hex_23.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicUnitaryTopCong
import Definitions.hex_11.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColumnRealDatumFockCombinationLargeDepth
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_4b.hex_53.Thm_GlobalTheory_FunObj_pairVec_apply
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ColFockPf
namespace GlobalTheory.ColFockPf
theorem _root_.solution {D : D7} {V : HSp D} (c : CoefA V) (χ : GA D V → ℂ)
    (hχ : ∀ z ∈ GinfC V, z ∈ Subgroup.center (GA D V) → ∀ w, c.ρ z⁻¹ w = χ z • w) (ξ : Module.Dual ℂ c.W)
    (Ψ : Bridge.Gf V → c.W) : HasCen V χ (pairVec c ξ Ψ) := by
  intro z h1 h2 h
  have hz : finHom V z = 1 := MonoidHom.mem_ker.1 h1
  have hz' : (finHom V).rangeRestrict z = 1 := Subtype.ext hz
  have e : (finHom V).rangeRestrict (h * z) = (finHom V).rangeRestrict h :=
    (map_mul _ _ _).trans ((congrArg ((finHom V).rangeRestrict h * ·) hz').trans (mul_one _))
  have e2 : c.ρ (h * z)⁻¹ = c.ρ z⁻¹ * c.ρ h⁻¹ := by rw [_root_.mul_inv_rev, map_mul]
  have e3 : ∀ w, c.ρ (h * z)⁻¹ w = χ z • c.ρ h⁻¹ w := fun w => (LinearMap.congr_fun e2 w).trans (hχ z h1 h2 _)
  refine (pairVec_apply c ξ Ψ (h * z)).trans ?_
  refine (congrArg ξ (e3 _)).trans ?_
  refine (ξ.map_smul _ _).trans ?_
  exact congrArg (fun q => χ z * ξ (c.ρ h⁻¹ (Ψ q))) e
end GlobalTheory.ColFockPf
