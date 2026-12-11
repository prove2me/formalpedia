-- Prove2me | Definitions.hex_74.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenOfIso
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenOfIso
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:09:58.946989+00:00
-- url     : https://prove2.me/theorems/742e0b18-6c5f-5efe-9412-16b6c4abf992
-- title:
--   Exists Gen Of Iso
-- statement:
--   Definitions and structural lemmas for Exists Gen Of Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGenOfIso.lean

import Mathlib
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_a7.hex_5e.Thm_GlobalTheory_AbLaw_SecOnR_compat
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_ArtinKernel_exists_glue
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_4a.hex_d8.Thm_GlobalTheory_CocycleGlue_exists_glue
import Theorems.hex_57.hex_5b.Thm_GlobalTheory_CommonField_HomOf_up
import Theorems.hex_8c.hex_14.Thm_GlobalTheory_CubeFrame_exists_glue
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_1e.hex_d4.Thm_GlobalTheory_DoubledPoint_inl_ne_inr
import Theorems.hex_19.hex_2e.Thm_GlobalTheory_Ex_OneGen_ThG_up
import Theorems.hex_94.hex_41.Thm_GlobalTheory_FamRep_exists_glue
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_5e.hex_7c.Thm_GlobalTheory_GlueModels_exists_glue
import Theorems.hex_24.hex_aa.Thm_GlobalTheory_GroupGlue_exists_glue
import Theorems.hex_85.hex_cb.Thm_GlobalTheory_HolSecAlg_exists_glue
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_6d.hex_2b.Thm_GlobalTheory_KS_Square_exists_glue
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_6b.hex_d0.Thm_GlobalTheory_MatchCoord_MeetsOpens_fn_ext
import Theorems.hex_2e.hex_9d.Thm_GlobalTheory_MatchTerm_Cl_down
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_e5.hex_71.Thm_GlobalTheory_PartialBundleGlue_exists_glue
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_9a.hex_82.Thm_GlobalTheory_PreUnif_IsPullMap_compat
import Theorems.hex_17.hex_4b.Thm_GlobalTheory_PullHermitian_exists_glue
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_b6.hex_51.Thm_GlobalTheory_RigidBundleGlue_exists_glue
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_3f.hex_d5.Thm_GlobalTheory_SS_StalkDer_gm_res
import Theorems.hex_4f.hex_bd.Thm_GlobalTheory_SS_exists_glue
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_61.hex_b0.Thm_GlobalTheory_SecSpread_exists_glue
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_cf.hex_49.Thm_GlobalTheory_SelfCube_exists_glue
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_1c.hex_b6.Thm_GlobalTheory_TateIsoFieldExt_down
import Theorems.hex_1a.hex_16.Thm_GlobalTheory_TateIsoFieldExt_up
import Theorems.hex_6a.hex_30.Thm_GlobalTheory_ThetaAffineGlue_exists_glue
import Theorems.hex_45.hex_2f.Thm_GlobalTheory_ThickGlue_exists_glue
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a4.hex_30.Thm_GlobalTheory_TorusQuotientGlue_exists_glue
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_01.hex_d4.Thm_GlobalTheory_ZH_CrdIso_rr
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_19.hex_9b.Thm_GlobalTheory_ZH_FrameNorm_exists_glue
import Theorems.hex_68.hex_e7.Thm_GlobalTheory_ZH_GlueTheta_exists_glue
import Theorems.hex_9b.hex_ac.Thm_GlobalTheory_ZH_PowSec_exists_glue
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_c5.hex_02.Thm_GlobalTheory_ZM_RepBC_rr
import Theorems.hex_27.hex_23.Thm_GlobalTheory_ZM_UnivProp_exists_glue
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
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_1b.hex_40.Thm_ReciprocityTheory_AnForm_R_WData_compat
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_59.hex_2b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_ext_unit
import Theorems.hex_91.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_glue_unit
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_b9.hex_fe.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_ext
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.Mum.Two
section Part
variable {X X₁ X₂ Y Z : Scheme.{0}}
structure IsPart (N : LB X) (M : LB X₁) (e : X₁ ⟶ X) (π : N.ι → M.ι) : Prop where
  mem : ∀ i x, e x ∈ N.U i ↔ x ∈ M.U (π i)
  g : ∀ (Z : Scheme.{0}) (ψ : Z ⟶ X₁) (z : Z) (i j : N.ι), ψ z ∈ M.U (π i) → ψ z ∈ M.U (π j) →
    gm (ψ ≫ e) z (N.U i ⊓ N.U j) (N.g i j) = gm ψ z (M.U (π i) ⊓ M.U (π j)) (M.g (π i) (π j))
def rs {N : LB X} {M : LB X₁} (e : X₁ ⟶ X) (π : N.ι → M.ι) (J : (Z ⟶ X) → N.ι) : (Z ⟶ X₁) → M.ι :=
  fun ψ => π (J (ψ ≫ e))
theorem IsPart.trans {N : LB X} {M : LB X₁} {M' : LB X₂} {e : X₁ ⟶ X} {π : N.ι → M.ι} {e' : X₂ ⟶ X₁} {π' : M.ι → M'.ι}
    (h : IsPart N M e π) (h' : IsPart M M' e' π') : IsPart N M' (e' ≫ e) (π' ∘ π) :=
  ⟨fun i x => (h.mem i (e' x)).trans (h'.mem _ x), fun Z ψ z i j hi hj => by
    rw [← Category.assoc]
    exact (h.g Z (ψ ≫ e') z i j ((h'.mem _ _).2 hi) ((h'.mem _ _).2 hj)).trans (h'.g Z ψ z _ _ hi hj)⟩
def cGen {A' A : LB Y} (c : ChartPull A' A (𝟙 Y)) (t : LB.Gen A) : LB.Gen A' :=
  ⟨fun i => res (c.le i) (t.s (c.idx i))⟩
def cSec {A' A : LB Y} (c : ChartPull A' A (𝟙 Y)) (s : LB.Sec A) : LB.Sec A' where
  f i := (Y.presheaf.map (homOfLE (c.le i : A'.U i ≤ A.U (c.idx i))).op).hom (s.f (c.idx i))
  compat i j := fn_ext fun y hy => by
    have hm : (𝟙 Y : Y ⟶ Y) y ∈ A.U (c.idx i) ⊓ A.U (c.idx j) := ⟨c.le i hy.1, c.le j hy.2⟩
    have e := congrArg (gs (𝟙 Y) y (A.U (c.idx i) ⊓ A.U (c.idx j))) (s.compat (c.idx i) (c.idx j))
    rw [gs_mul _ y _ hm, gs_res _ y _ hm, gs_res _ y _ hm, gs_unit _ y _ hm, ← c.g y i j hy.1 hy.2] at e
    rw [gs_mul _ y _ hy, gs_res _ y _ hy, gs_res _ y _ hy, gs_unit _ y _ hy]
    exact (gs_res _ y _ hy.1 _).trans (e.trans (congrArg _ (gs_res _ y _ hy.2 _).symm))
variable {N : LB X} {M : LB X₁} {e : X₁ ⟶ X} {π : N.ι → M.ι} (h : IsPart N M e π)
  {K : Type} [Fintype K] {φ : K → (Y ⟶ X₁)} {ε : K → ℤ}
include h
def IsPart.up (φ : K → (Y ⟶ X₁)) (ε : K → ℤ) :
    ChartPull (LB.LinComb N (fun k => φ k ≫ e) ε) (LB.LinComb M φ ε) (𝟙 Y) :=
  have le : ∀ j : K → N.ι, LB.wchart N (fun k => φ k ≫ e) j ≤ LB.wchart M φ (fun k => π (j k)) :=
    fun _ _ hy => Set.mem_iInter.2 fun k => (h.mem _ _).1 (Set.mem_iInter.1 hy k)
  { idx := fun j k => π (j k)
    le := le
    g := fun y j j' hj hj' => by
      refine (gm_linComb N _ ε (𝟙 Y) y j j' hj hj').trans
        (Eq.trans (Finset.prod_congr rfl fun k _ => congrArg (· ^ ε k) ?_)
          (gm_linComb M φ ε (𝟙 Y) y _ _ (le j hj) (le j' hj')).symm)
      rw [← Category.assoc]
      exact h.g _ _ y _ _ (Set.mem_iInter.1 (le j hj) k) (Set.mem_iInter.1 (le j' hj') k) }
def IsPart.down (σ : M.ι → N.ι) (hσ : ∀ i, π (σ i) = i) (φ : K → (Y ⟶ X₁)) (ε : K → ℤ) :
    ChartPull (LB.LinComb M φ ε) (LB.LinComb N (fun k => φ k ≫ e) ε) (𝟙 Y) :=
  have le : ∀ j : K → M.ι, LB.wchart M φ j ≤ LB.wchart N (fun k => φ k ≫ e) (fun k => σ (j k)) :=
    fun _ _ hy => Set.mem_iInter.2 fun k => (h.mem _ _).2 (by rw [hσ]; exact Set.mem_iInter.1 hy k)
  { idx := fun j k => σ (j k)
    le := le
    g := fun y j j' hj hj' => by
      refine (gm_linComb M φ ε (𝟙 Y) y j j' hj hj').trans
        (Eq.trans (Finset.prod_congr rfl fun k _ => congrArg (· ^ ε k) ?_)
          (gm_linComb N _ ε (𝟙 Y) y _ _ (le j hj) (le j' hj')).symm)
      rw [← Category.assoc, h.g _ _ y _ _ (by rw [hσ]; exact Set.mem_iInter.1 hj k)
        (by rw [hσ]; exact Set.mem_iInter.1 hj' k)]
      have : ∀ a b a' b', a = a' → b = b' → gm (𝟙 Y ≫ φ k) y (M.U a ⊓ M.U b) (M.g a b) =
          gm (𝟙 Y ≫ φ k) y (M.U a' ⊓ M.U b') (M.g a' b') := by rintro _ _ _ _ rfl rfl; rfl
      exact this _ _ _ _ (hσ _).symm (hσ _).symm }
def IsPart.gen (t : LB.Gen (LB.LinComb M φ ε)) : LB.Gen (LB.LinComb N (fun k => φ k ≫ e) ε) := cGen (h.up φ ε) t
def IsPart.sec (s : LB.Sec (LB.LinComb M φ ε)) : LB.Sec (LB.LinComb N (fun k => φ k ≫ e) ε) := cSec (h.up φ ε) s
end Part
section Iso
variable {X X₁ X₂ Y Y₀ Z : Scheme.{0}} {N : LB X} {M : LB X₁} {e : X₁ ⟶ X} {π : N.ι → M.ι} {M' : LB X₂} {e' : X₂ ⟶ X}
  {π' : N.ι → M'.ι} {K K' : Type} [Fintype K] [Fintype K'] {φ : K → (Y₀ ⟶ X₁)} {ε : K → ℤ} {β : Y ⟶ Y₀}
  {φ' : K' → (Y ⟶ X₂)} {ε' : K' → ℤ}
def isoVal (w : LB.Iso (LB.LinComb M' φ' ε') ((LB.LinComb M φ ε).pull β)) (p : Z ⟶ Y) (z : Z) (J : (Z ⟶ X₁) → M.ι)
    (J' : (Z ⟶ X₂) → M'.ι) : (Z.presheaf.stalk z)ˣ :=
  gm p z _ (w.s (fun _ k => J (p ≫ β ≫ φ k), fun k => J' (p ≫ φ' k)))
variable (h : IsPart N M e π) (h' : IsPart N M' e' π')
include h h'
end Iso
section Join
variable {X₁ X₂ Z : Scheme.{0}}
theorem inl_ne_inr (x : X₁) (y : X₂) : (coprod.inl : X₁ ⟶ X₁ ⨿ X₂) x ≠ (coprod.inr : X₂ ⟶ X₁ ⨿ X₂) y := fun h =>
  (isCompl_range_inl_inr X₁ X₂).1 (Set.singleton_subset_iff.2 ⟨x, rfl⟩) (Set.singleton_subset_iff.2 ⟨y, h.symm⟩) rfl
theorem inl_or_inr (p : (X₁ ⨿ X₂ : Scheme.{0})) :
    (∃ x, (coprod.inl : X₁ ⟶ X₁ ⨿ X₂) x = p) ∨ ∃ y, (coprod.inr : X₂ ⟶ X₁ ⨿ X₂) y = p :=
  (isCompl_range_inl_inr X₁ X₂).sup_eq_top.ge (Set.mem_univ p)
def jU (U₁ : X₁.Opens) (U₂ : X₂.Opens) : (X₁ ⨿ X₂).Opens :=
  (coprod.inl : X₁ ⟶ X₁ ⨿ X₂) ''ᵁ U₁ ⊔ (coprod.inr : X₂ ⟶ X₁ ⨿ X₂) ''ᵁ U₂
theorem mem_jU_inl (U₁ : X₁.Opens) (U₂ : X₂.Opens) (x : X₁) : (coprod.inl : X₁ ⟶ X₁ ⨿ X₂) x ∈ jU U₁ U₂ ↔ x ∈ U₁ := by
  refine ⟨?_, fun h => Or.inl ⟨x, h, rfl⟩⟩
  rintro (⟨y, hy, e⟩ | ⟨y, -, e⟩)
  · exact (coprod.inl : X₁ ⟶ X₁ ⨿ X₂).isOpenEmbedding.injective e ▸ hy
  · exact (inl_ne_inr x y e.symm).elim
theorem mem_jU_inr (U₁ : X₁.Opens) (U₂ : X₂.Opens) (x : X₂) : (coprod.inr : X₂ ⟶ X₁ ⨿ X₂) x ∈ jU U₁ U₂ ↔ x ∈ U₂ := by
  refine ⟨?_, fun h => Or.inr ⟨x, h, rfl⟩⟩
  rintro (⟨y, -, e⟩ | ⟨y, hy, e⟩)
  · exact (inl_ne_inr y x e).elim
  · exact (coprod.inr : X₂ ⟶ X₁ ⨿ X₂).isOpenEmbedding.injective e ▸ hy
theorem exists_glue (W : (X₁ ⨿ X₂).Opens) (U₁ : X₁.Opens) (U₂ : X₂.Opens)
    (h₁ : ∀ x, (coprod.inl : X₁ ⟶ X₁ ⨿ X₂) x ∈ W → x ∈ U₁) (h₂ : ∀ x, (coprod.inr : X₂ ⟶ X₁ ⨿ X₂) x ∈ W → x ∈ U₂)
    (a₁ : Γ(X₁, U₁)ˣ) (a₂ : Γ(X₂, U₂)ˣ) : ∃ a : Γ(X₁ ⨿ X₂, W)ˣ,
      (∀ (Z : Scheme.{0}) (ψ : Z ⟶ X₁) (z : Z), (coprod.inl : X₁ ⟶ X₁ ⨿ X₂) (ψ z) ∈ W →
        gm (ψ ≫ coprod.inl) z W a = gm ψ z U₁ a₁) ∧
      ∀ (Z : Scheme.{0}) (ψ : Z ⟶ X₂) (z : Z), (coprod.inr : X₂ ⟶ X₁ ⨿ X₂) (ψ z) ∈ W →
        gm (ψ ≫ coprod.inr) z W a = gm ψ z U₂ a₂ := by
  obtain ⟨b₁, e₁⟩ := exists_ext_unit (coprod.inl : X₁ ⟶ X₁ ⨿ X₂) ((coprod.inl : X₁ ⟶ X₁ ⨿ X₂) ⁻¹ᵁ W) (res h₁ a₁)
  obtain ⟨b₂, e₂⟩ := exists_ext_unit (coprod.inr : X₂ ⟶ X₁ ⨿ X₂) ((coprod.inr : X₂ ⟶ X₁ ⨿ X₂) ⁻¹ᵁ W) (res h₂ a₂)
  let V : Bool → (X₁ ⨿ X₂).Opens := fun b => Bool.rec
    ((coprod.inl : X₁ ⟶ X₁ ⨿ X₂) ''ᵁ ((coprod.inl : X₁ ⟶ X₁ ⨿ X₂) ⁻¹ᵁ W))
    ((coprod.inr : X₂ ⟶ X₁ ⨿ X₂) ''ᵁ ((coprod.inr : X₂ ⟶ X₁ ⨿ X₂) ⁻¹ᵁ W)) b
  have le : ∀ b, V b ≤ W := by rintro (_ | _) _ ⟨y, hy, rfl⟩ <;> exact hy
  obtain ⟨a, ha⟩ := glue_unit W V le (fun p hp => by
      rcases inl_or_inr p with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact TopologicalSpace.Opens.mem_iSup.2 ⟨false, x, hp, rfl⟩
      · exact TopologicalSpace.Opens.mem_iSup.2 ⟨true, x, hp, rfl⟩)
    (fun b => Bool.rec (motive := fun b => Γ(X₁ ⨿ X₂, V b)ˣ) b₁ b₂ b) (by
      rintro (_ | _) (_ | _) p ⟨hp, hp'⟩
      · rfl
      · obtain ⟨x, -, e⟩ := hp
        obtain ⟨y, -, e'⟩ := hp'
        exact (inl_ne_inr x y (e.trans e'.symm)).elim
      · obtain ⟨x, -, e⟩ := hp
        obtain ⟨y, -, e'⟩ := hp'
        exact (inl_ne_inr y x (e'.trans e.symm)).elim
      · rfl)
  refine ⟨a, fun Z ψ z hz => ?_, fun Z ψ z hz => ?_⟩
  · exact (gm_res _ z (le false) ⟨ψ z, hz, rfl⟩ a).symm.trans ((congrArg _ (ha false)).trans
      ((e₁ Z ψ z hz).trans (gm_res ψ z _ hz _)))
  · exact (gm_res _ z (le true) ⟨ψ z, hz, rfl⟩ a).symm.trans ((congrArg _ (ha true)).trans
      ((e₂ Z ψ z hz).trans (gm_res ψ z _ hz _)))
variable (M₁ : LB X₁) (M₂ : LB X₂)
theorem exists_join_g (p q : M₁.ι × M₂.ι) :
    ∃ a : Γ(X₁ ⨿ X₂, jU (M₁.U p.1) (M₂.U p.2) ⊓ jU (M₁.U q.1) (M₂.U q.2))ˣ,
      (∀ (Z : Scheme.{0}) (ψ : Z ⟶ X₁) (z : Z), ψ z ∈ M₁.U p.1 → ψ z ∈ M₁.U q.1 →
        gm (ψ ≫ coprod.inl) z _ a = gm ψ z _ (M₁.g p.1 q.1)) ∧
      ∀ (Z : Scheme.{0}) (ψ : Z ⟶ X₂) (z : Z), ψ z ∈ M₂.U p.2 → ψ z ∈ M₂.U q.2 →
        gm (ψ ≫ coprod.inr) z _ a = gm ψ z _ (M₂.g p.2 q.2) := by
  obtain ⟨a, h₁, h₂⟩ := exists_glue (jU (M₁.U p.1) (M₂.U p.2) ⊓ jU (M₁.U q.1) (M₂.U q.2))
    (M₁.U p.1 ⊓ M₁.U q.1) (M₂.U p.2 ⊓ M₂.U q.2)
    (fun x hx => ⟨(mem_jU_inl _ _ x).1 hx.1, (mem_jU_inl _ _ x).1 hx.2⟩)
    (fun x hx => ⟨(mem_jU_inr _ _ x).1 hx.1, (mem_jU_inr _ _ x).1 hx.2⟩) (M₁.g p.1 q.1) (M₂.g p.2 q.2)
  exact ⟨a, fun Z ψ z a b => h₁ Z ψ z ⟨(mem_jU_inl _ _ _).2 a, (mem_jU_inl _ _ _).2 b⟩,
    fun Z ψ z a b => h₂ Z ψ z ⟨(mem_jU_inr _ _ _).2 a, (mem_jU_inr _ _ _).2 b⟩⟩
def join : LB (X₁ ⨿ X₂) :=
  ⟨M₁.ι × M₂.ι, fun p => jU (M₁.U p.1) (M₂.U p.2), fun p q => (exists_join_g M₁ M₂ p q).choose⟩
variable {M₁ M₂}
abbrev rl (J : (Z ⟶ X₁ ⨿ X₂) → (join M₁ M₂).ι) : (Z ⟶ X₁) → M₁.ι := rs (N := join M₁ M₂) coprod.inl Prod.fst J
abbrev rr (J : (Z ⟶ X₁ ⨿ X₂) → (join M₁ M₂).ι) : (Z ⟶ X₂) → M₂.ι := rs (N := join M₁ M₂) coprod.inr Prod.snd J
end Join
end GlobalTheory.Mum.Two


