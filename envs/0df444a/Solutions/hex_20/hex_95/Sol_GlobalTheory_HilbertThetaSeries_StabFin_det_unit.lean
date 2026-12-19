-- Prove2me | solution 1 for GlobalTheory.HilbertThetaSeries.StabFin.det_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T18:52:05.585289+00:00
-- url     : https://prove2.me/submissions/81d5f0b3-29fc-4ff1-bd99-5778dc7900bc

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_e1.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_FiniteNarrowIdeleClassesAndUnitsModSquares
import Definitions.hex_62.hex_c4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_MaximalCompactGL2FiniteAdeleCharacterization
import Definitions.hex_11.hex_52.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_StabilizerEqScalarMulCongruenceMulFinset
import Theorems.hex_35.hex_cf.Thm_GlobalTheory_HilbertThetaSeries_StabFin_det_toFin
import Theorems.hex_eb.hex_b0.Thm_GlobalTheory_HilbertThetaSeries_StabFin_exists_unit
import Theorems.hex_ad.hex_dd.Thm_Formalism_DivisionValues_RationalHermitianForm_det_ne_zero
import Theorems.hex_ec.hex_8a.Thm_Formalism_FourierDecayAlt_P_B2x3_Grp_val_mul
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_2f.hex_51.Thm_Formalism_FourierDecayAlt_Q_LieAlgebraWeightVectors_exists_unit
import Theorems.hex_4b.hex_58.Thm_Formalism_HC_D7_exists_unit
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_cc.hex_2b.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_val_mul
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_75.hex_c7.Thm_Formalism_L2_Th1_F_PeriodAreaSignLemmas_det_ne_zero
import Theorems.hex_c7.hex_f3.Thm_Formalism_MainNotions_PairMembershipBlocks_val_mul
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_87.hex_23.Thm_GlobalTheory_AmpModel_exists_unit
import Theorems.hex_d5.hex_48.Thm_GlobalTheory_AnalyticHom_val_mul
import Theorems.hex_46.hex_bb.Thm_GlobalTheory_AssocDescent_exists_unit
import Theorems.hex_35.hex_28.Thm_GlobalTheory_CoordSep_IsThetaFam_exists_unit
import Theorems.hex_40.hex_07.Thm_GlobalTheory_ExtendLineBundle_exists_unit
import Theorems.hex_35.hex_64.Thm_GlobalTheory_FourthSide_exists_unit
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_FrameCmp_GeoCmp_exists_unit
import Theorems.hex_e9.hex_07.Thm_GlobalTheory_FrameCmp_TraitCmp_exists_unit
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_5f.hex_ed.Thm_GlobalTheory_GalChar_exists_unit
import Theorems.hex_d4.hex_47.Thm_GlobalTheory_GenLimit_exists_unit
import Theorems.hex_f9.hex_8c.Thm_GlobalTheory_GeneratorLaw_Rep_exists_unit
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_a7.hex_aa.Thm_GlobalTheory_KeyOnPol_exists_unit
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_64.hex_24.Thm_GlobalTheory_LevelComparison_exists_unit
import Theorems.hex_f1.hex_4f.Thm_GlobalTheory_LineFinite_exists_unit
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_59.hex_b4.Thm_GlobalTheory_LowDet_det_ne_zero
import Theorems.hex_79.hex_5b.Thm_GlobalTheory_MapToProj_exists_unit
import Theorems.hex_16.hex_69.Thm_GlobalTheory_MemLoc_LogEx_exists_unit
import Theorems.hex_9d.hex_34.Thm_GlobalTheory_NewPrime_det_ne_zero
import Theorems.hex_a1.hex_49.Thm_GlobalTheory_ProjVar_Var_val_mul
import Theorems.hex_d5.hex_97.Thm_GlobalTheory_PullIso_val_mul
import Theorems.hex_7d.hex_4a.Thm_GlobalTheory_RiemannRel_det_ne_zero
import Theorems.hex_e5.hex_40.Thm_GlobalTheory_SS_LiftTorus_exists_unit
import Theorems.hex_a1.hex_9c.Thm_GlobalTheory_SecLift_exists_unit
import Theorems.hex_56.hex_ea.Thm_GlobalTheory_SimAlg_det_ne_zero
import Theorems.hex_82.hex_c9.Thm_GlobalTheory_SimilLocal_det_ne_zero
import Theorems.hex_fe.hex_82.Thm_GlobalTheory_SimilUnit_IsVal_exists_unit
import Theorems.hex_4b.hex_39.Thm_GlobalTheory_Specialise_HasCoords_exists_unit
import Theorems.hex_09.hex_98.Thm_GlobalTheory_T_maximalCompactGL2_finiteAdele_characterization
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_95.hex_37.Thm_GlobalTheory_TransferCompare_BoundedDenominators_exists_unit
import Theorems.hex_be.hex_10.Thm_GlobalTheory_UT_PrimPull_exists_unit
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_ba.hex_10.Thm_GlobalTheory_ZH_CrdIso_exists_unit
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_ab.hex_b6.Thm_GlobalTheory_ZH_PowSec_exists_unit
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_76.hex_b6.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_exists_unit
import Theorems.hex_02.hex_f7.Thm_PI_QuotSetU_UnitaryGroupMassFormula_ModW_MG_val_mul
import Theorems.hex_55.hex_51.Thm_ReciprocityTheory_ChartRestriction_DS_S7_InhabA_det_ne_zero
import Theorems.hex_e2.hex_04.Thm_Reformulated_AutPerF_IsPrimitive_exists_unit
import Theorems.hex_e4.hex_f1.Thm_WlocSk_HM_Grp_val_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.StabFin
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.HilbertThetaSeries.StabFin
theorem _root_.solution {g k : GL (Fin 2) (Af F)} (hk : k ∈ KLev F 2 1) {δ : GL (Fin 2) F} (h : toFin δ = g * k * g⁻¹) :
    ∃ ε : (𝓞 F)ˣ, ((ε : 𝓞 F) : F) = δ.val.det := by
  obtain ⟨H1, -, -, H4, -⟩ := GlobalTheory.T.maximalCompactGL2_finiteAdele_characterization F
  refine exists_unit (fun w => ?_) δ.det_ne_zero
  have e : (toFin δ).val.det = k.val.det := by
    rw [h, Units.val_mul, Units.val_mul, Matrix.det_units_conj]
  rw [← H4, ← det_toFin, e]
  exact ((H1 k).1 hk).2 w
end GlobalTheory.HilbertThetaSeries.StabFin
