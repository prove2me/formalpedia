-- Prove2me | solution 1 for UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.L5.kern_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T17:47:12.939925+00:00
-- url     : https://prove2.me/submissions/b45cd196-6f65-4814-b34c-872e4127895e

import Definitions.hex_60.hex_0e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_P5meas
import Definitions.hex_70.hex_ac.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_GaussianWeightRealNonneg
import Definitions.hex_16.hex_f2.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_KernelMeasureBoundAndMeasurability
import Definitions.hex_f8.hex_f2.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_AbsoluteConvergenceHolds
import Theorems.hex_88.hex_19.Thm_Formalism_DegreeFormula_PPowSum_slice
import Theorems.hex_ec.hex_8a.Thm_Formalism_FourierDecayAlt_P_B2x3_Grp_val_mul
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_cc.hex_2b.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_val_mul
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_ff.hex_50.Thm_Formalism_L2_SG_Pf_Cnt_StabilizerQuotient_smul_def
import Theorems.hex_db.hex_fa.Thm_Formalism_L2_SG_Pf_G9_smul_def
import Theorems.hex_c5.hex_01.Thm_Formalism_L2_SG_Pf_NormUnitsOrthogonality_NU_norm_mul
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_bc.hex_a9.Thm_Formalism_L2_Th1_A_Plus_map_inv
import Theorems.hex_d7.hex_35.Thm_Formalism_MainNotions_DIV_Ev_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_c7.hex_f3.Thm_Formalism_MainNotions_PairMembershipBlocks_val_mul
import Theorems.hex_02.hex_af.Thm_Formalism_ResultantValuation_ParabolicCounting_smul_def
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_d5.hex_48.Thm_GlobalTheory_AnalyticHom_val_mul
import Theorems.hex_32.hex_9d.Thm_GlobalTheory_FlagBundle_Mat_map_inv
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_83.hex_0d.Thm_GlobalTheory_FlagBundle_Mat_mul_inv
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_ad.hex_16.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockSumMultiplicities_SecondTwistCrystallineSmall_le
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_a1.hex_49.Thm_GlobalTheory_ProjVar_Var_val_mul
import Theorems.hex_d5.hex_97.Thm_GlobalTheory_PullIso_val_mul
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_49.hex_31.Thm_GlobalTheory_SmallExtLift_Rel_slice
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_3f.hex_90.Thm_PI_PolynomialProperness_GN_mul_inv
import Theorems.hex_02.hex_f7.Thm_PI_QuotSetU_UnitaryGroupMassFormula_ModW_MG_val_mul
import Theorems.hex_6c.hex_e2.Thm_PI_VolStabSW_HasDens_le
import Theorems.hex_a4.hex_0e.Thm_PI_VolStabS_HasDens_le
import Theorems.hex_0f.hex_8d.Thm_PI_VolStabW_HasDens_le
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_1a.hex_c9.Thm_WlocSk_Grp_mul_inv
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
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Base
open scoped Matrix SchwartzMap
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published
open NumberField.mixedEmbedding
open scoped Classical nonZeroDivisors
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.L5
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
set_option linter.unusedSectionVars false
namespace UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.L5
theorem _root_.solution (c : HeightOneSpectrum (𝓞 F) → ℕ) {κ : ℂ}
    (hkern : ∀ A Z : Ad F, adelicFourier F (slice c A) Z = κ * kernF c A Z)
    (hdom : ∀ A Z Z' : Ad F, Z'.1 = Z.1 →
      (condZ c Z → Z'.2 ∈ idealFiniteAdeles (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ)) →
      ‖kernF c A Z‖ ≤ ‖H1 F A‖ * ‖H1 F Z'‖) {μ : IdeleGroup F}
    (hμ1 : ∀ Z : Ad F, (μ • Z).1 = Z.1)
    (hμ2 : ∀ Z : Ad F, condZ c Z → (μ • Z).2 ∈ idealFiniteAdeles (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ))
    (Yid τ : IdeleGroup F) (a : Fˣ) (ξ : F) :
    ‖kern c (Yid : Ad F) (τ * diagonal F a) ξ‖ ≤ ‖κ‖ * (ideleModule F τ : ℝ)⁻¹ *
      (‖H1 F ((τ * Yid) • algebraMap F (Ad F) (a : F))‖ *
        ‖H1 F ((μ * τ⁻¹) • algebraMap F (Ad F) (((a⁻¹ : Fˣ) : F) * ξ))‖) := by
  have hA : ((τ * diagonal F a : IdeleGroup F) : Ad F) * (Yid : Ad F) =
      (τ * Yid) • algebraMap F (Ad F) (a : F) := by
    rw [Units.smul_def, smul_eq_mul, Units.val_mul, Units.val_mul, coe_diagonal]
    ring
  have hZ : (τ * diagonal F a)⁻¹ • algebraMap F (Ad F) ξ =
      τ⁻¹ • algebraMap F (Ad F) (((a⁻¹ : Fˣ) : F) * ξ) := by
    rw [mul_inv, ← map_inv (diagonal F) a, Units.smul_def, Units.smul_def, smul_eq_mul, smul_eq_mul,
      Units.val_mul, coe_diagonal, map_mul, mul_assoc]
  have hmod : ideleModule F (τ * diagonal F a) = ideleModule F τ := by
    rw [map_mul, ideleModule_diagonal, mul_one]
  have h := hdom ((τ * Yid) • algebraMap F (Ad F) (a : F)) (τ⁻¹ • algebraMap F (Ad F) (((a⁻¹ : Fˣ) : F) * ξ))
    (μ • (τ⁻¹ • algebraMap F (Ad F) (((a⁻¹ : Fˣ) : F) * ξ))) (hμ1 _) (hμ2 _)
  rw [smul_smul] at h
  unfold kern
  rw [hkern, hA, hZ, hmod, norm_mul, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (ideleModule F τ).2.le]
  calc ((ideleModule F τ : ℝ))⁻¹ * (‖κ‖ * ‖kernF c ((τ * Yid) • algebraMap F (Ad F) (a : F))
        (τ⁻¹ • algebraMap F (Ad F) (((a⁻¹ : Fˣ) : F) * ξ))‖)
      ≤ ((ideleModule F τ : ℝ))⁻¹ * (‖κ‖ * (‖H1 F ((τ * Yid) • algebraMap F (Ad F) (a : F))‖ *
        ‖H1 F ((μ * τ⁻¹) • algebraMap F (Ad F) (((a⁻¹ : Fˣ) : F) * ξ))‖)) := by
        gcongr
        exact inv_nonneg.2 (ideleModule F τ).2.le
    _ = _ := by ring
end UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.L5
