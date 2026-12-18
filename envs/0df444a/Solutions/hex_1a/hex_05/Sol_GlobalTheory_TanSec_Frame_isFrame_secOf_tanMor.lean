-- Prove2me | solution 1 for GlobalTheory.TanSec.Frame.isFrame_secOf_tanMor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-17T22:06:08.342214+00:00
-- url     : https://prove2.me/submissions/40a801a0-d9ed-4b38-a851-0d926b34d106

import Mathlib
import Definitions.hex_a4.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenImmersionChart
import Definitions.hex_74.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfIsGrpPullback
import Definitions.hex_43.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameOfProjective
import Definitions.hex_67.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualPullback
import Definitions.hex_c9.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentSectionsFormFrame
import Theorems.hex_2f.hex_26.Thm_GlobalTheory_TanSec_Frame_isIso_theta
import Theorems.hex_b5.hex_69.Thm_GlobalTheory_TanSec_Frame_frames_pullback
import Theorems.hex_78.hex_44.Thm_GlobalTheory_TanSec_Frame_isFrame_secOf
import Theorems.hex_38.hex_e8.Thm_GlobalTheory_TanSec_Frame_exists_unique_coords
import Theorems.hex_3d.hex_fb.Thm_GlobalTheory_TanSec_Frame_isFrame_form
import Theorems.hex_aa.hex_eb.Thm_GlobalTheory_TanSec_Frame_tanMor_eq
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_df.hex_b7.Thm_GlobalTheory_DualPull_isIso_theta
import Theorems.hex_bb.hex_b0.Thm_GlobalTheory_HolPeriods_Uniformises_comp_equiv
import Theorems.hex_d9.hex_63.Thm_GlobalTheory_IsQuasiRegularSeq_comp_equiv
import Theorems.hex_53.hex_8f.Thm_GlobalTheory_LieVB_exists_isFrame_omega
import Theorems.hex_21.hex_4c.Thm_GlobalTheory_PointUnif_IsExp_comp_equiv
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_dc.hex_47.Thm_GlobalTheory_VB_IsFrame_comp_equiv
import Theorems.hex_a2.hex_1b.Thm_GlobalTheory_VB_IsFrame_map_iso
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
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
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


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
open CategoryTheory Limits AlgebraicGeometry NumberField TopologicalSpace MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj
open GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.LieMet GlobalTheory.LocM GlobalTheory.LocM.TanPair GlobalTheory.DualPull
open GlobalTheory.Twist (resM resM_self)
open ReciprocityTheory.ChartRestriction.G.Pdiv (specO ptMap LieG dualScale)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TanSec GlobalTheory.TanSec.Frame
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {X : Scheme.{0}}
  {t : SAB H X} {R : Type} [CommRing R] {x : Sp R ⟶ X}
namespace GlobalTheory.TanSec.Frame
theorem _root_.solution {Z : Scheme.{0}} (j : Sp R ⟶ Z) [IsOpenImmersion j] (π : Z ⟶ X) {Dw : Datum H}
    {l : Level H} {c : Coeff l} {f : c.F →+* R} {u : Vecs Dw t R} (hu : LocM.IsFrame t f (j ≫ π) u) {r : ℕ}
    (y : Fin r → Σ τ : E →+* ℂ, Fin (Dw.mult τ)) (hy : Function.Bijective y) :
    VB.IsFrame fun i => secOf j ((Scheme.Modules.pullback π).obj (omega t.G))
      ((Scheme.Modules.pullbackComp j π).hom.app _ ≫ tanMor t.G (j ≫ π) (u (y i).1 (y i).2)) := by
  have := t.semi
  have := t.semi.smooth
  have h₁ := (isFrame_form _ (exists_unique_coords hu)).comp_equiv (Equiv.ofBijective y hy)
  have h₂ := h₁.map_iso (dualIso ((Scheme.Modules.pullbackComp j π).app (omega t.G))).hom
  refine isFrame_secOf j _ (isIso_theta _ (frames_pullback π (exists_isFrame_omega t.G))) _ ?_
  refine (congrArg VB.IsFrame (funext fun i => ?_)).mpr h₂
  rw [tanMor_eq (hu.1 (y i).1 (y i).2).1]
  rfl
end GlobalTheory.TanSec.Frame
