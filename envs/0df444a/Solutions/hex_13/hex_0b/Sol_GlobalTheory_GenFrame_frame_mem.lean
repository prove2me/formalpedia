-- Prove2me | solution 1 for GlobalTheory.GenFrame.frame_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T22:38:38.790222+00:00
-- url     : https://prove2.me/submissions/4aabe627-599b-4603-8158-cc18d82f966c

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_13.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationBaseChangeModels
import Definitions.hex_c4.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmpStOfSabExtNormalSt
import Definitions.hex_4c.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SabExtNormalStOfHomExtNormalSt
import Definitions.hex_68.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenImmersionQuasiFiniteLocusOfIsIntegral
import Definitions.hex_6e.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericFiberNormalReduced
import Definitions.hex_d0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAffineLieBasisBaseChange
import Definitions.hex_1c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetBundleInvertibleSectionsLocal
import Theorems.hex_58.hex_10.Thm_GlobalTheory_GenFrame_ev_frameFn
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_80.hex_1f.Thm_GlobalTheory_AnalyticHom_le_preimage_mono
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_ff.hex_8c.Thm_GlobalTheory_CubeValues_le_preimage_inf
import Theorems.hex_d1.hex_a1.Thm_GlobalTheory_CxPts_ev_res
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_aa.hex_1f.Thm_GlobalTheory_FlagBundle_Mat_inv_mul
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_9f.hex_f4.Thm_GlobalTheory_FlagMod_ev_detChg
import Theorems.hex_b9.hex_e9.Thm_GlobalTheory_FlagMod_ev_unit_inv
import Theorems.hex_44.hex_29.Thm_GlobalTheory_FlagMod_le_preimage_inf
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_1e.hex_b8.Thm_GlobalTheory_GeneratorLaw_Rep_unit
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_64.hex_59.Thm_GlobalTheory_KS_InvHom_inv_mul
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_44.hex_8d.Thm_GlobalTheory_KS_PtDual_ev_res
import Theorems.hex_fa.hex_ca.Thm_GlobalTheory_LevelExpansion_wchart_le
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_82.hex_5e.Thm_GlobalTheory_PolFin_ev_pull_g
import Theorems.hex_9f.hex_ec.Thm_GlobalTheory_PolFin_tanPull_tanEquiv
import Theorems.hex_d8.hex_52.Thm_GlobalTheory_PsiAbelian_ev_res
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_c6.hex_14.Thm_GlobalTheory_SS_WtRat_ev_res
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_0c.hex_25.Thm_GlobalTheory_ZH_TorsFrame_le_preimage_inf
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
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
noncomputable section
open GlobalTheory GlobalTheory.GenFrame
open MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.FlagMod GlobalTheory.Reg
open GlobalTheory.PolFin (tanEquiv tanPull_tanEquiv)
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem)
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
  {Zs : Scheme.{0}} {p : Zs ⟶ Y.X} {V : Zs.Opens} {n : ℕ}
  (B : ∀ (S : Type) [CommRing S] (z : Sp S ⟶ Zs), ⊤ ≤ z ⁻¹ᵁ V → Module.Basis (Fin n) S (TanM (z ≫ p) Y.t.G))
  (hB : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S') (z : Sp S ⟶ Zs) (z' : Sp S' ⟶ Zs)
    (h : ⊤ ≤ z ⁻¹ᵁ V) (h' : ⊤ ≤ z' ⁻¹ᵁ V), spMap φ ≫ z = z' → ∀ (e : spMap φ ≫ z ≫ p = z' ≫ p) (j : Fin n),
      tanPull φ e (B S z h j) = B S' z' h' j)
  (hA : ∀ M : MChart Y, IsAffineOpen (p ⁻¹ᵁ M.U ⊓ V))
include hB
namespace GlobalTheory.GenFrame
theorem _root_.solution : frame B hA ∈ secOn ((detOm Y).pull p) V := by
  intro J J'
  apply ext_ev
  intro S _ z hz
  have hV : ⊤ ≤ z ⁻¹ᵁ V := le_preimage_mono (inf_le_left.trans inf_le_left) hz
  have hJ : ⊤ ≤ z ⁻¹ᵁ ((detOm Y).pull p).U J := le_preimage_mono (inf_le_left.trans inf_le_right) hz
  have hJ' : ⊤ ≤ z ⁻¹ᵁ ((detOm Y).pull p).U J' := le_preimage_mono inf_le_right hz
  have hM0 : ⊤ ≤ (z ≫ p) ⁻¹ᵁ (detOm Y).U (J PUnit.unit) :=
    le_preimage_map p (LB.wchart_le (detOm Y) (fun _ : PUnit => p) J PUnit.unit) hJ
  have hM : ⊤ ≤ (z ≫ p) ⁻¹ᵁ (J PUnit.unit).U := hM0
  have hM0' : ⊤ ≤ (z ≫ p) ⁻¹ᵁ (detOm Y).U (J' PUnit.unit) :=
    le_preimage_map p (LB.wchart_le (detOm Y) (fun _ : PUnit => p) J' PUnit.unit) hJ'
  have hM' : ⊤ ≤ (z ≫ p) ⁻¹ᵁ (J' PUnit.unit).U := hM0'
  have hpre : ∀ W : Y.X.Opens, ⊤ ≤ (z ≫ p) ⁻¹ᵁ W → ⊤ ≤ z ⁻¹ᵁ (p ⁻¹ᵁ W) := by
    intro W h
    rwa [← Scheme.Hom.comp_preimage]
  have hW : ⊤ ≤ z ⁻¹ᵁ (p ⁻¹ᵁ (J PUnit.unit).U ⊓ V) := le_preimage_inf (hpre _ hM) hV
  have hW' : ⊤ ≤ z ⁻¹ᵁ (p ⁻¹ᵁ (J' PUnit.unit).U ⊓ V) := le_preimage_inf (hpre _ hM') hV
  have hMM : ⊤ ≤ (z ≫ p) ⁻¹ᵁ ((J PUnit.unit).U ⊓ (J' PUnit.unit).U) := le_preimage_inf hM hM'
  rw [map_mul, ev_res z _ hz (le_preimage_inf hV hJ), ev_res z _ hz (le_preimage_inf hV hJ'),
    ev_res z _ hz (le_preimage_inf hJ hJ')]
  rw [frame, frame, ev_res z _ _ hW, ev_res z _ _ hW']
  rw [ev_frameFn B hB hA _ z hW hV hM, ev_frameFn B hB hA _ z hW' hV hM']
  rw [GlobalTheory.FlagMod.ev_pull_g (detOm Y) p J J' z (le_preimage_inf hJ hJ') hMM]
  change _ = ev (z ≫ p) _ hMM ((detChg (J PUnit.unit) (J' PUnit.unit))⁻¹).val * _
  rw [ev_unit_inv]
  have hu : ((Units.map (ev (z ≫ p) _ hMM).toMonoidHom (detChg (J PUnit.unit) (J' PUnit.unit)) : Sˣ) : S) =
      rdet ((lieBasis (J PUnit.unit) (z ≫ p) hM).toMatrix (lieBasis (J' PUnit.unit) (z ≫ p) hM')) :=
    ev_detChg _ _ (z ≫ p) hM hM' hMM
  rw [← rdet_toMatrix_mul (B S z hV) (lieBasis (J PUnit.unit) (z ≫ p) hM) (lieBasis (J' PUnit.unit) (z ≫ p) hM'),
    ← hu, mul_left_comm, Units.inv_mul, _root_.mul_one]
end GlobalTheory.GenFrame
