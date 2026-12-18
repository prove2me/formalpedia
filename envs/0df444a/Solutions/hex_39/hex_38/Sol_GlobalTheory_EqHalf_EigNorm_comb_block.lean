-- Prove2me | solution 1 for GlobalTheory.EqHalf.EigNorm.comb_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T00:12:51.998783+00:00
-- url     : https://prove2.me/submissions/7c689b53-1e81-4fd7-981d-9dfba0d5976c

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_0e.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayAgree
import Definitions.hex_38.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NatCastNeZeroG
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_df.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatMatTransposeMulGram
import Definitions.hex_73.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LengthLetters
import Definitions.hex_da.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnMinorNormInequality
import Definitions.hex_bc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullResult
import Definitions.hex_3a.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointResultOfFull
import Definitions.hex_51.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisTorsionChars
import Definitions.hex_08.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdExpoSingle
import Definitions.hex_e6.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelPresentingDivisor
import Definitions.hex_79.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsTrans
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelMap
import Definitions.hex_bc.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineTangentBasisLocallyStatement
import Definitions.hex_b4.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormalModelOverProjectiveStatement
import Definitions.hex_73.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionCharExtendsDivisibleLevelStatement
import Definitions.hex_8d.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalHeightPrimeComparison
import Theorems.hex_40.hex_24.Thm_GlobalTheory_EqHalf_EigNorm_comb_concat
import Theorems.hex_4a.hex_24.Thm_Formalism_L2_Pj_LieRel_comb_iff
import Theorems.hex_7e.hex_be.Thm_GlobalTheory_FlagEmb_IsLieEmb_comb_iff
import Theorems.hex_54.hex_9f.Thm_GlobalTheory_FrameLift_comb_iff
import Theorems.hex_95.hex_d0.Thm_GlobalTheory_GradedPieces_comb_iff
import Theorems.hex_68.hex_d2.Thm_GlobalTheory_IntegralCombination_sum_eq_zero
import Theorems.hex_1a.hex_ee.Thm_GlobalTheory_LieLocBasis_comb_iff
import Theorems.hex_67.hex_d4.Thm_GlobalTheory_LineNorm_Chart_comb_iff
import Theorems.hex_91.hex_6b.Thm_GlobalTheory_PowBasis_comb_iff
import Theorems.hex_0d.hex_b9.Thm_GlobalTheory_Proof_frame_combination_coeff_unique_comb_iff
import Theorems.hex_60.hex_1e.Thm_GlobalTheory_Reg_ReframeEx_comb_iff
import Theorems.hex_50.hex_dd.Thm_GlobalTheory_ShFam_Descent_TanRel_comb_iff
import Theorems.hex_6e.hex_ed.Thm_GlobalTheory_ShFam_OpenReg_comb_iff
import Theorems.hex_45.hex_70.Thm_GlobalTheory_ShFam_Pad_Pull_comb_iff
import Theorems.hex_83.hex_69.Thm_GlobalTheory_ThetaGeom_comb_iff
import Theorems.hex_c9.hex_e9.Thm_GlobalTheory_TransferCompare_comb_iff
import Theorems.hex_e3.hex_44.Thm_GlobalTheory_TwistBC_Tr_comb_iff
import Theorems.hex_c4.hex_c6.Thm_GlobalTheory_TwistBC_comb_iff
import Theorems.hex_fd.hex_68.Thm_GlobalTheory_UU_TwistNonvan_sum_eq_zero
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx GlobalTheory.ConstLat
open scoped Classical
open GlobalTheory.EqHalf
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.DIV.Cons (intO)
open Formalism.L2.Pj GlobalTheory.HalfGeo GlobalTheory.LineNorm MonObj ReciprocityTheory.ChartRestriction.G.PullbackSections
open GlobalTheory GlobalTheory.EqHalf GlobalTheory.EqHalf.EigNorm
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {c : Coeff l} {X : Scheme.{0}} {t : SAB H X}
namespace GlobalTheory.EqHalf.EigNorm
theorem _root_.solution {k : Type} [CommRing k] {x : Sp k ⟶ X} {u : GlobalTheory.LocM.Vecs Dw t k} (hu : ∀ τ i, IsTanAtG t x (u τ i))
    (τ : E →+* ℂ) (a : Letter Dw → k) (ha : ∀ y, y.1 ≠ τ → a y = 0) (w : Sp (DualNumber k) ⟶ t.G.left) :
    IsCombAtG t x (u τ) (fun j => a ⟨τ, j⟩) w ↔
      IsCombAtG t x (fun i : Fin (letters Dw).length => u ((letters Dw).get i).1 ((letters Dw).get i).2)
        (fun i => a ((letters Dw).get i)) w := by
  rw [comb_concat hu, GlobalTheory.LineNorm.Chart.comb_iff (hu τ), Fintype.sum_sigma, Finset.sum_eq_single τ
    (fun σ _ hσ => Finset.sum_eq_zero fun i _ => by rw [ha ⟨σ, i⟩ hσ, zero_smul]) (fun h => absurd (Finset.mem_univ _) h)]
end GlobalTheory.EqHalf.EigNorm
