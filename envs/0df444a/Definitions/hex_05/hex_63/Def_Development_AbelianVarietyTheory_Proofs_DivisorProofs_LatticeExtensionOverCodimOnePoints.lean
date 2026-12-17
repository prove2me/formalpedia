-- Prove2me | Definitions.hex_05.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeExtensionOverCodimOnePoints
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeExtensionOverCodimOnePoints
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:25:09.215636+00:00
-- url     : https://prove2.me/theorems/05636557-c18b-524a-b47c-a6680f3b555b
-- title:
--   Lattice Extension Over Codim One Points
-- statement:
--   Definitions and structural lemmas for Lattice Extension Over Codim One Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeExtensionOverCodimOnePoints.lean

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_d3.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortExactMapOfIso
import Definitions.hex_97.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortExactVectorBundlesRankAdd
import Definitions.hex_9a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalSubringGenericPoint
import Definitions.hex_1a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeAndEigenDegrees
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_4a.hex_9f.Thm_Formalism_L2_Pj_gen_unit
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_75.hex_a7.Thm_GlobalTheory_CubeLift_app_app
import Theorems.hex_cb.hex_df.Thm_GlobalTheory_CurveRootGeometry_DegRel_trans
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_c5.hex_df.Thm_GlobalTheory_ExtLB_top_le
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_96.hex_85.Thm_GlobalTheory_FlagLocal_Same_symm
import Theorems.hex_53.hex_d2.Thm_GlobalTheory_FlagLocal_Same_trans
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_0c.hex_1b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelPairAction_LevAct_congr
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_b7.hex_a5.Thm_GlobalTheory_PolFan_Subordinate_trans
import Theorems.hex_d7.hex_b4.Thm_GlobalTheory_PolyNorm_gen_map
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_0f.hex_63.Thm_GlobalTheory_QCoh_pullbackSections_res
import Theorems.hex_7e.hex_c0.Thm_GlobalTheory_QCoh_pullbackSections_smul
import Theorems.hex_25.hex_79.Thm_GlobalTheory_QCoh_pullback_map_app_pullbackSections
import Theorems.hex_0a.hex_bf.Thm_GlobalTheory_QCoh_res_pullbackSections
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_5a.hex_f9.Thm_GlobalTheory_Retract_appLE_comp_appLE
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_22.hex_eb.Thm_GlobalTheory_TwoSeq_tr_app
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_2a.hex_80.Thm_GlobalTheory_VB_Sub_incl_app_mem
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_cd.hex_a3.Thm_GlobalTheory_Vert_DivPull_pullbackSquare_app
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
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
import Theorems.hex_68.hex_b2.Thm_P2M_ReciprocityTheory_ChartRestriction_G_FD_HermitianPairingAlgebra_smul_mem__5cba0dccb7e4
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
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_83.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_pf
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.VB GlobalTheory.TwoSeq GlobalTheory.BadPt GlobalTheory.FlagLocal
open GlobalTheory.QCoh (pullbackSections res_pullbackSections pullbackSections_res pullback_map_app_pullbackSections app_app
  pullbackSections_smul)
open GlobalTheory.Twist (resM resM_resM resM_self app_resM resM_smul germ_resM)
namespace GlobalTheory.LatticeExt
local notation "pb" => Scheme.Modules.pullback
local notation "pf" => Scheme.Modules.pushforward
section Germ
variable {X S : Scheme.{0}}
def IsGerm (g : S ⟶ X) (x : X) : Prop :=
  (∀ W : X.Opens, x ∈ W → ⊤ ≤ g ⁻¹ᵁ W) ∧
    ∀ c : Γ(S, ⊤), ∃ (W : X.Opens) (_ : x ∈ W) (h : ⊤ ≤ g ⁻¹ᵁ W) (a : Γ(X, W)), g.appLE W ⊤ h a = c
variable {g : S ⟶ X} {F : X.Modules} {r : ℕ}
variable [IsIntegral X]
end Germ
section Open
variable {X Y : Scheme.{0}} (a : Y ⟶ X) [IsOpenImmersion a]
end Open
section Lattice
variable {X T : Scheme.{0}} {R K : Type} [CommRing R] [Field K] [Algebra R K] {f : Sp R ⟶ X} {j : T ⟶ X} {ξ : Sp K ⟶ T}
  (w : spMap (algebraMap R K) ≫ f = ξ ≫ j) {x : X} (hf : IsGerm f x)
include w hf in
theorem top_le {W : X.Opens} (hx : x ∈ W) : ⊤ ≤ ξ ⁻¹ᵁ j ⁻¹ᵁ W := by
  rw [← Scheme.Hom.comp_preimage, ← w, Scheme.Hom.comp_preimage]
  exact fun q _ => hf.1 W hx trivial
def gen (M : T.Modules) {W : X.Opens} (hx : x ∈ W) : Γ((pf j).obj M, W) →+ Γ((pb ξ).obj M, ⊤) where
  toFun s := pullbackSections ξ M (top_le w hf hx) s
  map_zero' := map_zero _
  map_add' _ _ := map_add _ _ _
variable {M M' : T.Modules} {W W' : X.Opens}
theorem gen_res (h : W' ≤ W) (hx : x ∈ W') (s : Γ((pf j).obj M, W)) :
    gen w hf M hx (resM _ h s) = gen w hf M (h hx) s :=
  pullbackSections_res ξ M (top_le w hf hx) (j.preimage_mono h) s
theorem gen_smul (hx : x ∈ W) (a : Γ(X, W)) (s : Γ((pf j).obj M, W)) :
    gen w hf M hx (a • s) = (spMap (algebraMap R K)).appTop (f.appLE W ⊤ (hf.1 W hx) a) • gen w hf M hx s := by
  refine (pullbackSections_smul ξ M (top_le w hf hx) (j.app W a) s).trans ?_
  congr 1
  have e : j.app W ≫ ξ.appLE _ ⊤ (top_le w hf hx) = f.appLE W ⊤ (hf.1 W hx) ≫ (spMap (algebraMap R K)).appTop := by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    erw [Scheme.Hom.appLE_comp_appLE]
    congr 1
    exact w.symm
  exact congr($e a)
theorem gen_map (φ : M ⟶ M') (hx : x ∈ W) (s : Γ((pf j).obj M, W)) :
    gen w hf M' hx (((pf j).map φ).app W s) = ((pb ξ).map φ).app ⊤ (gen w hf M hx s) :=
  (pullback_map_app_pullbackSections ξ φ _ s).symm
theorem gen_unit (F : X.Modules) (hx : x ∈ W) (s : Γ(F, W)) :
    gen w hf _ hx ((tr (𝟙 ((pb j).obj F))).app W s) = resSec w F (pullbackSections f F (hf.1 W hx) s) := by
  rw [tr_app]
  exact (Vert.DivPull.pullbackSquare_app w F (hf.1 W hx) le_top le_rfl (top_le w hf hx) s).symm
variable (R) in

def IsLat {N : (Sp K).Modules} (L : Γ(N, ⊤) → Prop) : Prop :=
  L 0 ∧ (∀ s t, L s → L t → L (s + t)) ∧ ∀ (c : Γ(Sp R, ⊤)) s, L s → L ((spMap (algebraMap R K)).appTop c • s)
theorem isLat_resSec (F : X.Modules) : IsLat R fun s => ∃ t, s = resSec w F t := by
  refine ⟨⟨0, by rw [resSec, map_zero, map_zero]⟩, ?_, ?_⟩
  · rintro _ _ ⟨t, rfl⟩ ⟨t', rfl⟩
    exact ⟨t + t', by rw [resSec, resSec, resSec, map_add, map_add]⟩
  · rintro c _ ⟨t, rfl⟩
    refine ⟨c • t, ?_⟩
    rw [resSec, resSec, pullbackSections_smul, Scheme.Modules.Hom.app_smul, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    rfl
variable {L : Γ((pb ξ).obj M, ⊤) → Prop} {L' : Γ((pb ξ).obj M', ⊤) → Prop}
def latSub (hL : IsLat R L) : Sub ((pf j).obj M) where
  sec W :=
    { carrier := {s | ∀ hx : x ∈ W, L (gen w hf M hx s)}
      add_mem' := fun hs ht hx => by rw [map_add]; exact hL.2.1 _ _ (hs hx) (ht hx)
      zero_mem' := fun hx => by rw [map_zero]; exact hL.1
      smul_mem' := fun a s hs hx => by rw [gen_smul]; exact hL.2.2 _ _ (hs hx) }
  res_mem h s hs hx := by rw [gen_res]; exact hs _
  mem_of_local H hx := by
    obtain ⟨W', h, hx', hs⟩ := H x hx
    have := hs hx'
    rwa [gen_res] at this
def latMap (hL : IsLat R L) (hL' : IsLat R L') (φ : M ⟶ M') (h : ∀ s, L s → L' (((pb ξ).map φ).app ⊤ s)) :
    (latSub w hf hL).toMod ⟶ (latSub w hf hL').toMod :=
  (latSub w hf hL').lift ((latSub w hf hL).incl ≫ (pf j).map φ) fun W s hx => by
    rw [← app_app, gen_map]
    exact h _ ((latSub w hf hL).incl_app_mem s hx)
def latUnit (F : X.Modules) : F ⟶ (latSub w hf (isLat_resSec w F)).toMod :=
  Sub.lift _ (tr (𝟙 _)) fun _ s hx => ⟨_, gen_unit w hf F hx s⟩
variable [IsIntegral T] (hξ : IsGerm ξ (genericPoint T)) {r : ℕ}
variable (hT : ∀ W₀ : T.Opens, genericPoint T ∈ W₀ → ∃ W : X.Opens, x ∈ W ∧ j ⁻¹ᵁ W ≤ W₀)
variable [IsOpenImmersion j] [IsIntegral X] {V : X.Opens} (hV : ∀ y ∈ V, y ≠ x → y ∈ j.opensRange)
end Lattice
end GlobalTheory.LatticeExt


