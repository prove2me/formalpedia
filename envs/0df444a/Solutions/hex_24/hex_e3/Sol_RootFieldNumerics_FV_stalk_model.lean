-- Prove2me | solution 1 for RootFieldNumerics.FV.stalk_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:59:22.376947+00:00
-- url     : https://prove2.me/submissions/bea771d2-fd21-4c83-847e-835bb12e2a71

import Definitions.hex_f9.hex_6d.Def_Development_WeilBound_CoreStatements_FlagImmersions_Transport
import Definitions.hex_ec.hex_52.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLie
import Definitions.hex_61.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PairSumFrameAtPoint
import Definitions.hex_8b.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspVolumeLimit
import Definitions.hex_7c.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_InteriorPointPolarisedStatement
import Definitions.hex_b6.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramMatrixChangeFrameStatement
import Definitions.hex_99.hex_22.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_InteriorPointLatticeDataStatement
import Definitions.hex_3e.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FibreLatticeLinearEquivStatement
import Definitions.hex_06.hex_78.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsModelOfEq
import Theorems.hex_9e.hex_bb.Thm_RootFieldNumerics_FV_exists_model_of_eq
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_44.hex_5e.Thm_Formalism_BaseCaseIdentities_OrdGE_add
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_6f.hex_4e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_add
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_0d.hex_20.Thm_GlobalTheory_AffineThickening_IsCoboundary_add
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_AffineThickening_Lifts_add
import Theorems.hex_a8.hex_80.Thm_GlobalTheory_AlphaPair_IsAlpha_map
import Theorems.hex_1e.hex_7c.Thm_GlobalTheory_AmpleBasis_Extends_add
import Theorems.hex_4e.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_add
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_add
import Theorems.hex_01.hex_30.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_extends_iff
import Theorems.hex_b9.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_mem_lat_iff
import Theorems.hex_35.hex_90.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_pt_smul
import Theorems.hex_23.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_base_scale
import Theorems.hex_79.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_isTanAt_base
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_b4.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_lieModel_exists
import Theorems.hex_50.hex_47.Thm_GlobalTheory_Degen_FormalEmb_tower
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_f2.hex_2d.Thm_GlobalTheory_DominatesStalk_eq_top_iff
import Theorems.hex_42.hex_82.Thm_GlobalTheory_EndOnTorsion_IsLocus_add
import Theorems.hex_5a.hex_05.Thm_GlobalTheory_Ex_Arch_Dict_IsPt_add
import Theorems.hex_06.hex_30.Thm_GlobalTheory_Ex_OneGen_UnivBasis_inj
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_67.hex_52.Thm_GlobalTheory_KS_IsCob_add
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_37.hex_05.Thm_GlobalTheory_MatchTerm_Cl_add
import Theorems.hex_8b.hex_91.Thm_GlobalTheory_MultiHilbert_EventuallyPoly_add
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_PullInt_alg
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_81.hex_ad.Thm_GlobalTheory_SS_Translates_extends_iff
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_SecRingIso_FnCorresp_add
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_SecRingIso_IsQuot_add
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_2d.hex_ae.Thm_GlobalTheory_TanMod_TanSp_pt_smul
import Theorems.hex_12.hex_17.Thm_GlobalTheory_ThetaFn_IsFnT_add
import Theorems.hex_4a.hex_18.Thm_GlobalTheory_ThetaMul_alg
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_03.hex_15.Thm_GlobalTheory_UU_SymSec_alg
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_91.hex_fc.Thm_GlobalTheory_Unif_PolyStep_tower
import Theorems.hex_3a.hex_52.Thm_GlobalTheory_UnivBasisMove_Rel_add
import Theorems.hex_da.hex_85.Thm_GlobalTheory_VolBasic_Eff_add
import Theorems.hex_88.hex_7d.Thm_GlobalTheory_VolPoly_IsSec_add
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_WCub_alg
import Theorems.hex_f5.hex_ff.Thm_GlobalTheory_ZH_PowSec_Reg_add
import Theorems.hex_09.hex_37.Thm_GlobalTheory_ZH_SecValue_ValM_add
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_63.hex_60.Thm_GlobalTheory_ZH_TwSec_IsProd_add
import Theorems.hex_ce.hex_59.Thm_GlobalTheory_ZJ_TestNorm_IsLift_centre
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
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
import Theorems.hex_c1.hex_59.Thm_P2M_GroundTheory_Global_firstInequality__66e81aacc9f0
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_3c.hex_09.Thm_P2M_UpperTheory_Reformulated_B_CoerciveOfPositiveDefinite_exists_coercive_of_posDef__05ec9a5f4d38
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_3d.hex_aa.Thm_P2M_UpperTheory_Reformulated_B_ExistsNsmulMem_exists_nsmul_mem__79c905849635
import Theorems.hex_e2.hex_e7.Thm_P2M_UpperTheory_Reformulated_B_ExistsValuationSubLeOne_exists_valuation_sub_le_one__2c694883c8a0
import Theorems.hex_3b.hex_f7.Thm_P2M_UpperTheory_Reformulated_B_ExistsZsmulMem_exists_zsmul_mem__0d93729e89df
import Theorems.hex_9c.hex_51.Thm_P2M_UpperTheory_Reformulated_B_Gub1_proof__5e3557ef2b02
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_cb.hex_f6.Thm_P2M_UpperTheory_Reformulated_B_Qh34_aux1__94f92b22043b
import Theorems.hex_d9.hex_12.Thm_P2M_UpperTheory_Reformulated_B_Qh34_aux2__09dfafc3a222
import Theorems.hex_fd.hex_39.Thm_P2M_UpperTheory_Reformulated_B_Qh34_infiniteTrace_algebraMap__e3e49869e150
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_53.hex_e6.Thm_P2M_UpperTheory_Reformulated_B_Qm7_exists_common_multiple__e387a76b269a
import Theorems.hex_3d.hex_b1.Thm_P2M_UpperTheory_Reformulated_B_Qm9_det_sq_eq_one_of_preserves_bilin__0c529749593d
import Theorems.hex_1d.hex_91.Thm_PositivityTheory_HtPt_Htat_lie_proj
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_bd.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_inj
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_86.hex_db.Thm_ReciprocityTheory_PGsh_Up_MulStable_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open scoped ComplexOrder
set_option backward.isDefEq.respectTransparency false
noncomputable section
open RootFieldNumerics
open RootFieldNumerics.FV
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {G : Over X} [GrpObj G]
namespace RootFieldNumerics.FV
theorem _root_.solution [IsCommMonObj G] [Smooth G.hom] {Li : Type} [AddCommGroup Li] [Module Ω Li] (M : LieModel G ξ Li)
    (hξ : IsCptGen ξ) {L : Type} [Field L] (z : Sp L ⟶ X) (h : genPt ξ ⤳ centre z) {V : Type} [AddCommGroup V]
    [Module L V] (Mz : LieModel G z V) :
    ∃ (T : Type) (_ : AddCommGroup T) (_ : Module (X.presheaf.stalk (centre z)) T)
      (M0 : LieModel (R := X.presheaf.stalk (centre z)) G (X.fromSpecStalk (centre z)) T) (i : T →+ Li) (β : T →+ V),
      (∀ t, M.Extends ⟨centre z, h⟩ (i t) (M0.pt t)) ∧
      (∀ t, Mz.pt (β t) = LieTangent.epsBase _ (LieTangent.spec_centre z) ≫ M0.pt t) ∧
      (∀ (a : X.presheaf.stalk (centre z)) t, i (a • t) = genMap ξ ⟨centre z, h⟩ a • i t) ∧
      (∀ (a : X.presheaf.stalk (centre z)) t, β (a • t) = (Scheme.stalkClosedPointTo z).hom a • β t) ∧
      (∀ e ∈ M.lat ⟨centre z, h⟩, ∃ t, i t = e) ∧
      (∀ ψ : T →+ L, (∀ (a : X.presheaf.stalk (centre z)) t, ψ (a • t) = (Scheme.stalkClosedPointTo z).hom a * ψ t) →
        ∃ F : V →ₗ[L] L, ∀ t, F (β t) = ψ t) ∧
      ∀ P : Submodule L V, (∀ t, β t ∈ P) → P = ⊤ := by
  obtain ⟨T, iT, mT, ⟨M0⟩⟩ := lieModel_exists X G (X.presheaf.stalk (centre z)) (X.fromSpecStalk (centre z))
  let q : Cpt ξ := ⟨centre z, h⟩
  have exi : ∀ t, ∃ e, M.pt e = LieTangent.epsBase (genMap ξ q) (LieTangent.spec_genMap ξ q) ≫ M0.pt t := fun t =>
    M.onto _ (LieTangent.isTanAt_base _ _ (M0.tan t))
  choose fi hfi using exi
  have exb : ∀ t, ∃ x, Mz.pt x = LieTangent.epsBase _ (LieTangent.spec_centre z) ≫ M0.pt t := fun t =>
    Mz.onto _ (LieTangent.isTanAt_base _ _ (M0.tan t))
  choose fb hfb using exb
  let i : T →+ Li := AddMonoidHom.mk' fi fun a b => M.inj (by rw [M.add, hfi, hfi, hfi, M0.add, comp_mul])
  let β : T →+ V := AddMonoidHom.mk' fb fun a b => Mz.inj (by rw [Mz.add, hfb, hfb, hfb, M0.add, comp_mul])
  have hi : ∀ t, M.pt (i t) = LieTangent.epsBase (genMap ξ q) (LieTangent.spec_genMap ξ q) ≫ M0.pt t := hfi
  have hβ : ∀ t, Mz.pt (β t) = LieTangent.epsBase _ (LieTangent.spec_centre z) ≫ M0.pt t := hfb
  have hext : ∀ t, M.Extends q (i t) (M0.pt t) := fun t => (M.extends_iff _ _ _).2 ⟨M0.tan t, hi t⟩
  have hsi : ∀ (a : X.presheaf.stalk (centre z)) t, i (a • t) = genMap ξ q a • i t := fun a t => M.inj (by
    rw [hi, LieModel.pt_smul, LieModel.pt_smul, hi, ← Category.assoc, LieTangent.base_scale, Category.assoc])
  have hsβ : ∀ (a : X.presheaf.stalk (centre z)) t, β (a • t) = (Scheme.stalkClosedPointTo z).hom a • β t :=
    fun a t => Mz.inj (by
      rw [hβ, LieModel.pt_smul, LieModel.pt_smul, hβ, ← Category.assoc, LieTangent.base_scale, Category.assoc]
      rfl)
  have honto : ∀ e ∈ M.lat q, ∃ t, i t = e := by
    intro e he
    obtain ⟨w, hw⟩ := (M.mem_lat_iff q e).1 he
    obtain ⟨t, rfl⟩ := M0.onto w hw.1
    refine ⟨t, M.inj ?_⟩
    rw [hi, ((M.extends_iff _ _ _).1 hw).2]
  letI alg : Algebra (X.presheaf.stalk (centre z)) L := (Scheme.stalkClosedPointTo z).hom.toAlgebra
  letI mV : Module (X.presheaf.stalk (centre z)) V := Module.compHom V (Scheme.stalkClosedPointTo z).hom
  have hmV : ∀ (a : X.presheaf.stalk (centre z)) (x : V), a • x = (Scheme.stalkClosedPointTo z).hom a • x :=
    fun _ _ => rfl
  haveI tower : IsScalarTower (X.presheaf.stalk (centre z)) L V :=
    ⟨fun a b x => by rw [Algebra.smul_def, hmV, mul_smul]; rfl⟩
  obtain ⟨M', hM'⟩ := exists_model_of_eq
    (show z = Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk (centre z)) L)) ≫ X.fromSpecStalk (centre z)
      from (LieTangent.spec_centre z).symm) Mz
  let j : T →ₗ[X.presheaf.stalk (centre z)] V :=
    { toFun := β
      map_add' := map_add β
      map_smul' := fun a t => hsβ a t }
  have hbc : IsBaseChange L j := (PositivityTheory.HtPt.Htat.lie_proj X G (X.presheaf.stalk (centre z)) (X.fromSpecStalk (centre z)) T M0).2.2
    L V M' j fun t => by
      rw [hM']
      exact congrArg (fun w => w.left) (hβ t)
  refine ⟨T, iT, mT, M0, i, β, hext, hβ, hsi, hsβ, honto, fun ψ hψ => ?_, fun P hP => ?_⟩
  · let ψl : T →ₗ[X.presheaf.stalk (centre z)] L :=
      { toFun := ψ
        map_add' := map_add ψ
        map_smul' := fun a t => by
          rw [hψ, RingHom.id_apply, Algebra.smul_def]
          rfl }
    exact ⟨hbc.lift ψl, fun t => hbc.lift_eq ψl t⟩
  · refine eq_top_iff.2 fun x _ => ?_
    exact hbc.inductionOn x (· ∈ P) P.zero_mem hP (fun c n hn => P.smul_mem c hn) (fun _ _ => P.add_mem)
end RootFieldNumerics.FV
