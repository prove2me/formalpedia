-- Prove2me | Definitions.hex_d8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionOfAppellHumbertThetaFunction
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionOfAppellHumbertThetaFunction
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:25:04.693238+00:00
-- url     : https://prove2.me/theorems/d8d8c5b1-723d-5a7b-a60c-8cf8f2c20a9c
-- title:
--   Exists Section Of Appell Humbert Theta Function
-- statement:
--   Definitions and structural lemmas for Exists Section Of Appell Humbert Theta Function, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSectionOfAppellHumbertThetaFunction.lean

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_5f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAHOfIsFactorAH
import Definitions.hex_1d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaNonvanishingBundleGenerated
import Definitions.hex_d8.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsProjectiveOverRingByChartsAbelianVariety
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_c4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_SectionsPowEqThetaLevelChar
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_10.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsRegularFnIffOfIsAffineOpen
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_c0.hex_d9.Thm_Formalism_L2_Pj_ex_add
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_AffineThickening_Lifts_pow
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_a1.hex_5e.Thm_GlobalTheory_AnArc_IsConvLine_mono
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_b0.hex_44.Thm_GlobalTheory_CommonField_DefinedOver_mono
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_ab.hex_3c.Thm_GlobalTheory_Ex_Mono_mono
import Theorems.hex_44.hex_02.Thm_GlobalTheory_Ex_NumD_Hom_Rel_pow
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_de.hex_32.Thm_GlobalTheory_Ex_Roots_pow
import Theorems.hex_ce.hex_e5.Thm_GlobalTheory_Ex_TwNest_Mult_pow
import Theorems.hex_0a.hex_27.Thm_GlobalTheory_FamGerm_Pt1_Red_mono
import Theorems.hex_1e.hex_b8.Thm_GlobalTheory_GeneratorLaw_Rep_unit
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_ff.hex_5a.Thm_GlobalTheory_KeyFam_Val_pow
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_b3.hex_17.Thm_GlobalTheory_KeyPow_ClauseH_mono
import Theorems.hex_2d.hex_96.Thm_GlobalTheory_KeyPow_KeyRule_mono
import Theorems.hex_62.hex_0b.Thm_GlobalTheory_KeyRoot_IsVal_pow
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_MulSplit_IsG_pow
import Theorems.hex_11.hex_75.Thm_GlobalTheory_PairingLevels_Rep_pow
import Theorems.hex_16.hex_92.Thm_GlobalTheory_Published_HeckeLAdicCharacter_full
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_bb.hex_da.Thm_GlobalTheory_RelExp_HolAt_pow
import Theorems.hex_08.hex_f7.Thm_GlobalTheory_SS_FrobLB_Fix_pow
import Theorems.hex_9c.hex_39.Thm_GlobalTheory_SimilUnit_IsVal_pow
import Theorems.hex_fb.hex_e2.Thm_GlobalTheory_Specialise_Specializes_pow
import Theorems.hex_83.hex_95.Thm_GlobalTheory_TateTower_LevelIso_pow
import Theorems.hex_be.hex_f9.Thm_GlobalTheory_TauTwist_IsScalarForm_pow
import Theorems.hex_5c.hex_3d.Thm_GlobalTheory_ThetaBundleSec_fr_pow_compat
import Theorems.hex_8f.hex_d6.Thm_GlobalTheory_ThetaBundleSym_HasFactor_pow
import Theorems.hex_d9.hex_f5.Thm_GlobalTheory_ThetaCompare_Reg_pow
import Theorems.hex_71.hex_c3.Thm_GlobalTheory_ThetaModelGroup_RegOn_mono
import Theorems.hex_97.hex_ba.Thm_GlobalTheory_TorsionLift_Im_pow
import Theorems.hex_a6.hex_7e.Thm_GlobalTheory_UT_CoefField_HE_pow
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_a2.hex_5e.Thm_GlobalTheory_UT_CoefVal_HV_pow
import Theorems.hex_29.hex_86.Thm_GlobalTheory_UT_PhiOrder_Rep_pow
import Theorems.hex_02.hex_ef.Thm_GlobalTheory_UT_SymFrame_GRep_pow
import Theorems.hex_87.hex_74.Thm_GlobalTheory_Vanishing_VanishesTo_mono
import Theorems.hex_77.hex_f0.Thm_GlobalTheory_VolPoly_IsSec_pow
import Theorems.hex_f0.hex_7e.Thm_GlobalTheory_ZH_FrameNorm_Reg_pow
import Theorems.hex_79.hex_93.Thm_GlobalTheory_ZH_PowSec_Reg_pow
import Theorems.hex_10.hex_f4.Thm_GlobalTheory_top_le_preimage_inf
import Theorems.hex_65.hex_fe.Thm_GlobalTheory_top_le_preimage_mono
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_c1.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimB_ex_add
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.TorusRM
open scoped nonZeroDivisors
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ThetaGAGA
variable {A : Over (Sp ℂ)} [GrpObj A] {M : LB A.left} {g : ℕ}
theorem top_le_of_lbPow (u : HolUnif A M g) (k : ℕ) (j : (lbPow M k).ι) {z : Fin g → ℂ}
    (hz : ⊤ ≤ (u.ex z).left ⁻¹ᵁ (lbPow M k).U j) : ⊤ ≤ (u.ex z).left ⁻¹ᵁ M.U (j PUnit.unit) :=
  GlobalTheory.top_le_preimage_mono _ (GlobalTheory.Cartier.lbPow_U M k j).le hz
def powFrame (u : HolUnif A M g) (k : ℕ) : HolUnif A (lbPow M k) g where
  ex := u.ex
  ex_add := u.ex_add
  ex_onto := u.ex_onto
  Λ := u.Λ
  ker := u.ker
  discrete := u.discrete
  full := u.full
  hol := u.hol
  fr j z := u.fr (j PUnit.unit) z ^ k
  fr_hol j := ((u.fr_hol (j PUnit.unit)).mono fun _ hz => top_le_of_lbPow u k j hz).pow k
  fr_ne j z hz := pow_ne_zero _ (u.fr_ne _ z (top_le_of_lbPow u k j hz))
  fr_compat i j z hz := GlobalTheory.ThetaBundleSec.fr_pow_compat u z k i j
    ((GlobalTheory.top_le_preimage_inf _ _ _).1 hz).1 ((GlobalTheory.top_le_preimage_inf _ _ _).1 hz).2
end GlobalTheory.ThetaGAGA


