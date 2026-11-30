-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_EulerVar_proof_ee8a30b6176f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:50:34.552544+00:00
-- url     : https://prove2.me/submissions/8a41f8b1-d978-4bd8-904c-ea9d7a2fdc15

import Mathlib
import Definitions.hex_0d.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CechHcSubsingletonOfBlock
import Definitions.hex_db.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_DegZero
import Definitions.hex_22.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechSES
import Definitions.hex_af.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechDDeg
import Definitions.hex_a2.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SnapperComponentMulX
import Definitions.hex_a1.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CechHcSubsingletonOfBij
import Definitions.hex_4a.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PQuotPartGraded
import Definitions.hex_49.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CechHcEqCoh
import Theorems.hex_c3.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_EulerVar_cechHc_eq_coh_6f973f52d0ec
import Theorems.hex_3a.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_EulerVar_coh_top_0e23255d7846
import Theorems.hex_71.hex_88.Thm_GroundTheory_Arith_Iwasawa_IsDistinguished_mul
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_f1.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_Bridge_isMultiHomogIdeal_iff_08bad36ad538
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_19.hex_32.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRational_full_8d5f762e8d7e
import Theorems.hex_45.hex_14.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRational_proof_c27e72dcc134
import Theorems.hex_d3.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRegular_full_ac03394930d4
import Theorems.hex_0f.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRegular_isMultiHomogIdeal_sup_span_9559967f1914
import Theorems.hex_cf.hex_84.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRegular_proof_e9bfb864d7e9
import Theorems.hex_a9.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivCycleSupport_full_b68354a103bc
import Theorems.hex_e9.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivCycleSupport_proof_d61a65c793bb
import Theorems.hex_58.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivPrincipalDegree_full_6e6f900afb9f
import Theorems.hex_23.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivPrincipalDegree_proof_91cbdf9130a4
import Theorems.hex_ae.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyShift_full_3e83791d07cb
import Theorems.hex_84.hex_06.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyShift_proof_788f8a1a83b2
import Theorems.hex_88.hex_59.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyUnique_full_1ae94674fa8c
import Theorems.hex_b0.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyUnique_proof_e0340555c578
import Theorems.hex_5c.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ExistsForm_full_b71e103d3043
import Theorems.hex_2e.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ExistsForm_proof_d5dace6f400d
import Theorems.hex_56.hex_00.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_GradedFinite_full_2dd95aaf6200
import Theorems.hex_25.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_GradedFinite_proof_4a0254b94345
import Theorems.hex_3c.hex_72.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbAddBlock_full_86bdbec1ad71
import Theorems.hex_d5.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbAddBlock_proof_430964d65828
import Theorems.hex_8c.hex_04.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbDegreeBound_full_0f663b3745c8
import Theorems.hex_fc.hex_48.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbDegreeBound_proof_bc085c65b8cd
import Theorems.hex_36.hex_75.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbEventuallyPoly_full_5a5c38a32bde
import Theorems.hex_3c.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbEventuallyPoly_isMultiHomogIdeal_sup_span_e78dfa2b1c24
import Theorems.hex_3a.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbExactDivide_full_0f2f0f58e172
import Theorems.hex_76.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbExactDivide_proof_2cb040962af2
import Theorems.hex_6f.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbIrrelevantZero_full_5ed47ff014e6
import Theorems.hex_ce.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbIrrelevantZero_proof_ecf8ad090624
import Theorems.hex_d0.hex_29.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumAdd_full_4432b4029401
import Theorems.hex_38.hex_76.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumAdd_proof_059e7dc472f4
import Theorems.hex_17.hex_08.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBaseChange_full_6df51af375e0
import Theorems.hex_92.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBaseChange_proof_a61ca187712b
import Theorems.hex_b1.hex_40.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBase_full_445a4fc5d4ad
import Theorems.hex_c5.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBase_proof_7031e1a11260
import Theorems.hex_17.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumSymm_full_f0ce13bb1efa
import Theorems.hex_f8.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumSymm_proof_70e6ef43d2f0
import Theorems.hex_4e.hex_58.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumUnique_full_8f84846f6911
import Theorems.hex_b6.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumUnique_proof_a93d885aebf6
import Theorems.hex_e5.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumZeroSlot_full_6a25c94c4fbb
import Theorems.hex_a2.hex_00.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumZeroSlot_proof_c5f44b3a0cb0
import Theorems.hex_c3.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MixedDiffConst_full_d8fe33f0d33f
import Theorems.hex_ec.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MixedDiffConst_proof_3f3db06eb8f6
import Theorems.hex_1e.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MultEqualsCoeff_full_9a265befc0bd
import Theorems.hex_a8.hex_46.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MultEqualsCoeff_proof_7c9b0279ef2d
import Theorems.hex_19.hex_07.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_isMultiHomogIdeal_sup_span_33355a37f805
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_70.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_proof_c7e248874611
import Theorems.hex_be.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PolyOfDiffs_full_8a29ddac6ae8
import Theorems.hex_99.hex_19.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PolyOfDiffs_proof_8e68944cb141
import Theorems.hex_f2.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PrimeFiltration_full_ddb66bf62e3b
import Theorems.hex_1e.hex_02.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PrimeFiltration_proof_ad209974f87b
import Theorems.hex_a0.hex_04.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProductWithProjectiveSpace_full_43857f204b40
import Theorems.hex_1d.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProductWithProjectiveSpace_proof_878b39cc99c3
import Theorems.hex_bd.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProjectionFormulaContracted_full_172c369c81be
import Theorems.hex_dc.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProjectionFormulaDegree_proof_0aacacc92e0d
import Theorems.hex_15.hex_89.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RelevantPrimeDimGe_full_0a5670f550c6
import Theorems.hex_6f.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RelevantPrimeDimGe_proof_f3a1f51a2659
import Theorems.hex_83.hex_15.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameHilbFn_full_6877e7527e38
import Theorems.hex_0a.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameHilbFn_proof_75a7cbad319e
import Theorems.hex_12.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameIntNum_full_0c9654587864
import Theorems.hex_2d.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameIntNum_proof_50f5ecdcc75d
import Theorems.hex_0b.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiHomog_full_d903e62f16ff
import Theorems.hex_eb.hex_07.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiHomog_proof_0a47e7848016
import Theorems.hex_6e.hex_47.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiProjPrime_full_96f7f7138ed3
import Theorems.hex_04.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiProjPrime_proof_175cae7f6f64
import Theorems.hex_65.hex_84.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_SplitRelDeg_full_2a21a1de630e
import Theorems.hex_a9.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_SplitRelDeg_proof_9b289c5f4e63
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_31.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_isMultiHomogIdeal_sup_span_d6446e50e3f0
import Theorems.hex_b4.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenSESStep_proof_3e1de966b9e3
import Theorems.hex_76.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_proof_09a1a8e80479
import Theorems.hex_49.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GradedSubquot_proof_ddca209f5ba6
import Theorems.hex_d4.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_H1GenerationDevissage_proof_680543fabc4b
import Theorems.hex_da.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_H1VanishingDevissage_cechCc_shift_6fa578faaefa
import Theorems.hex_63.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_H1VanishingDevissage_isMGraded_shift_8de855010c1d
import Theorems.hex_c6.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_H1VanishingDevissage_proof_a93c73148448
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_97.hex_22.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_QuotPartGraded_proof_5074117096db
import Theorems.hex_37.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_QuotPartGraded_quotPart_eq_0061a685bae8
import Theorems.hex_48.hex_30.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDDeg_full_162cba0a9756
import Theorems.hex_95.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechMapDeg_full_9d784ee30066
import Theorems.hex_b1.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_cechMap_comp_eq_zero_13a4340ef3f2
import Theorems.hex_6f.hex_50.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_cechMap_exact_9781d4892fd1
import Theorems.hex_ee.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_cechMap_injective_b309a64d4e2e
import Theorems.hex_81.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_cechMap_lift_856e42c9af97
import Theorems.hex_e7.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_proof_e28bd9a02645
import Theorems.hex_3c.hex_77.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechTop_full_a79b334ef4b9
import Theorems.hex_25.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_EulerPoly_proof_433dedf4f6ba
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
import Theorems.hex_0c.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_snapper_colon_X_024966f16e0b
import Theorems.hex_9c.hex_60.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_Objects_isMultiHomogIdeal_iff_9750ca4c6c9d
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (cechHc quotPart CechC)
noncomputable section
set_option maxHeartbeats 1600000
open EulerVar
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace EulerVar
theorem _root_.solution (hSq : KH.CechDSqStatement) (hE : EulerSES.Statement) : EulerVar.Statement := by
  classical
  intro F _ K _ _ ι _ _ V v hV hfV hfW hfU m
  set x : MvPolynomial (Σ k, ι k) F := X v with hx
  set W := V.colon (Ideal.span {x}) with hW
  set U := V ⊔ Ideal.span {x} with hU
  set e : K → ℤ := Pi.single v.1 1 with he

  have hWV : W ≤ Submodule.comap (LinearMap.mulLeft (MvPolynomial (Σ k, ι k) F) x) V := fun p hp => by
    rw [hW, Submodule.mem_colon_span_singleton, smul_eq_mul] at hp
    rw [Submodule.mem_comap, LinearMap.mulLeft_apply, mul_comm]
    exact hp
  let g : (MvPolynomial (Σ k, ι k) F ⧸ W) →ₗ[MvPolynomial (Σ k, ι k) F] (MvPolynomial (Σ k, ι k) F ⧸ V) :=
    Submodule.mapQ W V (LinearMap.mulLeft _ x) hWV
  let h : (MvPolynomial (Σ k, ι k) F ⧸ V) →ₗ[MvPolynomial (Σ k, ι k) F] (MvPolynomial (Σ k, ι k) F ⧸ U) :=
    Submodule.factor (le_sup_left : V ≤ U)
  have hg_mk : ∀ p, g (Ideal.Quotient.mk W p) = Ideal.Quotient.mk V (x * p) := fun p => rfl
  have hh_mk : ∀ p, h (Ideal.Quotient.mk V p) = Ideal.Quotient.mk U p := fun p => rfl
  have hinj : Function.Injective g := by
    refine (injective_iff_map_eq_zero g).2 fun a ha => ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [hg_mk, Ideal.Quotient.eq_zero_iff_mem] at ha
    rw [Ideal.Quotient.eq_zero_iff_mem, hW, Submodule.mem_colon_span_singleton, smul_eq_mul, mul_comm]
    exact ha
  have hsurj : Function.Surjective h := fun b => by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨Ideal.Quotient.mk V p, hh_mk p⟩
  have hex : LinearMap.range g = LinearMap.ker h := by
    ext b
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [LinearMap.mem_range, LinearMap.mem_ker, hh_mk, Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [hg_mk, Ideal.Quotient.eq] at ha
      have h1 : x * p ∈ U := Ideal.mem_sup_right (Ideal.mul_mem_right p _ (Ideal.subset_span rfl))
      have h2 : x * p - q ∈ U := Ideal.mem_sup_left ha
      have := U.sub_mem h1 h2
      rwa [sub_sub_cancel] at this
    · intro hq
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hq
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hb
      refine ⟨Ideal.Quotient.mk W r, ?_⟩
      rw [hg_mk, Ideal.Quotient.eq]
      have : x * r - (a + r * x) = -a := by ring
      rw [this]
      exact V.neg_mem ha

  have hVW : NumbersDVR.IsMultiHomogIdeal W := snapper_colon_X hV v
  have hVU : NumbersDVR.IsMultiHomogIdeal U :=
    FieldNumbers.isMultiHomogIdeal_sup_span hV (isWeightedHomogeneous_X F (NumbersDVR.blockWeight ι) v)
  have grV := HilbertSamuel.QuotPartGraded.proof F K ι V ((NumbersDVR.Objects.isMultiHomogIdeal_iff V).1 hV)
  have grW := HilbertSamuel.QuotPartGraded.proof F K ι W ((NumbersDVR.Objects.isMultiHomogIdeal_iff W).1 hVW)
  have grU := HilbertSamuel.QuotPartGraded.proof F K ι U ((NumbersDVR.Objects.isMultiHomogIdeal_iff U).1 hVU)
  have grW' := HilbertSamuel.H1VanishingDevissage.isMGraded_shift grW (-e)
  have hxe : IsWeightedHomogeneous (HilbertSamuel.QuotPartGraded.blockWeight ι) x e := by
    have := isWeightedHomogeneous_X F (HilbertSamuel.QuotPartGraded.blockWeight ι) v
    convert this using 1
    ext k
    simp [HilbertSamuel.QuotPartGraded.blockWeight, he, Pi.single_apply]
  have hg : KH.IsMGradedMap F ι (fun d => quotPart F W (d + -e)) (quotPart F V) g := by
    intro c y hy
    change y ∈ quotPart F W (c + -e) at hy
    rw [HilbertSamuel.QuotPartGraded.quotPart_eq] at hy ⊢
    obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.1 hy
    refine Submodule.mem_map.2 ⟨x * p, ?_, rfl⟩
    rw [mem_weightedHomogeneousSubmodule]
    have hc : c = e + (c + -e) := by abel
    rw [hc]
    exact hxe.mul hp
  have hh : KH.IsMGradedMap F ι (quotPart F V) (quotPart F U) h := by
    intro c y hy
    rw [HilbertSamuel.QuotPartGraded.quotPart_eq] at hy ⊢
    obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.1 hy
    exact Submodule.mem_map.2 ⟨p, hp, rfl⟩
  have hCA : ∀ n, KH.cechCc ι (fun d => quotPart F W (d + -e)) m n = KH.cechCc ι (quotPart F W) (m - e) n := by
    intro n
    rw [HilbertSamuel.H1VanishingDevissage.cechCc_shift, sub_eq_add_neg]

  have key := hE F (fun n => CechC F ι (MvPolynomial (Σ k, ι k) F ⧸ W) n)
    (fun n => CechC F ι (MvPolynomial (Σ k, ι k) F ⧸ V) n) (fun n => CechC F ι (MvPolynomial (Σ k, ι k) F ⧸ U) n)
    (fun n => KH.cechCc ι (quotPart F W) (m - e) n) (fun n => KH.cechCc ι (quotPart F V) m n)
    (fun n => KH.cechCc ι (quotPart F U) m n)
    (fun n => (KH.cechD F ι _ n).restrictScalars F) (fun n => (KH.cechD F ι _ n).restrictScalars F)
    (fun n => (KH.cechD F ι _ n).restrictScalars F)
    (fun n => (KH.cechMap F ι g n).restrictScalars F) (fun n => (KH.cechMap F ι h n).restrictScalars F)
    (∑ k, (Fintype.card (ι k) - 1))
    (fun n y hy => KHCechDDeg.full F K ι _ (quotPart F W) (m - e) n y hy)
    (fun n y hy => KHCechDDeg.full F K ι _ (quotPart F V) m n y hy)
    (fun n y hy => KHCechDDeg.full F K ι _ (quotPart F U) m n y hy)
    (fun n y _ => LinearMap.congr_fun (hSq F K ι _ n) y) (fun n y _ => LinearMap.congr_fun (hSq F K ι _ n) y)
    (fun n y _ => LinearMap.congr_fun (hSq F K ι _ n) y)
    (fun n y hy => (KHCechMapDeg.full F K ι _ _ _ _ g m n hg).1 y (by rw [hCA]; exact hy))
    (fun n y hy => (KHCechMapDeg.full F K ι _ _ _ _ h m n hh).1 y hy)
    (fun n y _ => LinearMap.congr_fun (KHCechMapDeg.full F K ι _ _ _ _ g m n hg).2 y)
    (fun n y _ => LinearMap.congr_fun (KHCechMapDeg.full F K ι _ _ _ _ h m n hh).2 y)
    (fun n y _ hy0 => KHCechSES.cechMap_injective hinj n (hy0.trans (map_zero _).symm))
    (fun n y _ => KHCechSES.cechMap_comp_eq_zero hex n y)
    (fun n y hy h0 => by
      obtain ⟨z, hz, hzy⟩ := KHCechSES.cechMap_exact grW' grV hg hinj hex hy h0
      exact ⟨z, (hCA n) ▸ hz, hzy⟩)
    (fun n y hy => KHCechSES.cechMap_lift grV grU hh hsurj hy)
    (fun n => ((cechHc_eq_coh _ _ n).2).1 (hfW (m - e) n))
    (fun n => ((cechHc_eq_coh _ _ n).2).1 (hfV m n))
    (fun n => ((cechHc_eq_coh _ _ n).2).1 (hfU m n))
    (coh_top _ _)
  have eA : ∀ n, (Module.finrank F (EulerSES.coh (fun n => KH.cechCc ι (quotPart F W) (m - e) n)
      (fun n => (KH.cechD F ι (MvPolynomial (Σ k, ι k) F ⧸ W) n).restrictScalars F) n) : ℤ) =
      Module.finrank F (cechHc ι (quotPart F W) (m - e) n) := fun n => by rw [(cechHc_eq_coh _ _ n).1]
  have eB : ∀ n, (Module.finrank F (EulerSES.coh (fun n => KH.cechCc ι (quotPart F V) m n)
      (fun n => (KH.cechD F ι (MvPolynomial (Σ k, ι k) F ⧸ V) n).restrictScalars F) n) : ℤ) =
      Module.finrank F (cechHc ι (quotPart F V) m n) := fun n => by rw [(cechHc_eq_coh _ _ n).1]
  have eC : ∀ n, (Module.finrank F (EulerSES.coh (fun n => KH.cechCc ι (quotPart F U) m n)
      (fun n => (KH.cechD F ι (MvPolynomial (Σ k, ι k) F ⧸ U) n).restrictScalars F) n) : ℤ) =
      Module.finrank F (cechHc ι (quotPart F U) m n) := fun n => by rw [(cechHc_eq_coh _ _ n).1]
  simp only [eA, eB, eC] at key
  have key' := congrArg (Int.cast : ℤ → ℚ) key
  push_cast at key'
  unfold eulerChar
  exact key'
end EulerVar
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
