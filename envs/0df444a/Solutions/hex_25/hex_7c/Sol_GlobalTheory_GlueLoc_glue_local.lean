-- Prove2me | solution 1 for GlobalTheory.GlueLoc.glue_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T13:04:20.228974+00:00
-- url     : https://prove2.me/submissions/1a41a9f0-83bd-410a-9826-85a01a861e43

import Mathlib
import Definitions.hex_20.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsChartOf
import Definitions.hex_02.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GlueSchemesOverOpensAlongCocycle
import Definitions.hex_8a.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSemiAbelianTripleGlueCommonGenericPart
import Definitions.hex_08.hex_af.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SemiAbelianHomExtendsUniquelyOverDvr
import Definitions.hex_5b.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabDescentOfFieldExtension
import Definitions.hex_77.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAbelianTripleGlueTwoOpenImmersions
import Definitions.hex_29.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackCoverModelsScheme
import Theorems.hex_e9.hex_0e.Thm_GlobalTheory_GlueLoc_of_cover_openImmersions
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_34.hex_af.Thm_GlobalTheory_AddLaw_Represents_of_equiv
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_90.hex_a5.Thm_GlobalTheory_FibreLinInd_top_le_iff
import Theorems.hex_f0.hex_d0.Thm_GlobalTheory_FinEt_IsSplitOfRank_of_isPullback
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f8.hex_ff.Thm_GlobalTheory_IsAffineQuotient_of_isPullback
import Theorems.hex_f4.hex_cf.Thm_GlobalTheory_IsPolynomialFunction_continuous
import Theorems.hex_6d.hex_d5.Thm_GlobalTheory_IsQuasiRegularSeq_of_isLocalization
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_55.hex_80.Thm_GlobalTheory_ModelRelCompare_densePart
import Theorems.hex_af.hex_65.Thm_GlobalTheory_PolFan_IsPolFanOn_of_equiv
import Theorems.hex_6e.hex_02.Thm_GlobalTheory_QuotModel_densePart
import Theorems.hex_2b.hex_c3.Thm_GlobalTheory_RatPointConn_of_isPullback
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_da.hex_95.Thm_GlobalTheory_SectionRing_isDomain
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat
import Theorems.hex_a2.hex_5d.Thm_GlobalTheory_Specialise_Specializes_of_isPullback
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_3a.hex_de.Thm_GlobalTheory_ThetaCone_isPrime
import Theorems.hex_40.hex_58.Thm_GlobalTheory_TorsionZero_top_le_iff
import Theorems.hex_2a.hex_07.Thm_GlobalTheory_TorsorUnit_IsTorsorOn_of_equiv
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_e7.hex_82.Thm_GlobalTheory_ZH_CrdCalc_top_le_iff
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_5b.hex_42.Thm_GlobalTheory_ZM_IsGaloisCover_of_isPullback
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isProper_str
import Theorems.hex_4f.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_isDomain
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_de.hex_69.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_SmoothFn_continuous
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef
noncomputable section
open GlobalTheory GlobalTheory.GlueLoc
namespace GlobalTheory.GlueLoc
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l}
    {c : Coeff l} {I : Type} [Finite I] {R : I → Type} [∀ i, CommRing (R i)] {a : I → 𝓞 c.F} {b : ∀ i, 𝓞 c.F →+* R i}
    {ω : ∀ i, R i →+* c.F} (C : ∀ i, Model Xo c (ω i)) (A : Scheme.{0}) (F : A ⟶ Sp (𝓞 c.F)) (ψ : ∀ i, (C i).X ⟶ A),
    IsCover (algebraMap (𝓞 c.F) c.F) R a b ω → (∀ i, IsPullback (ψ i) (C i).s F (spMap (b i))) →
    (∀ i k, (C i).j ≫ ψ i = (C k).j ≫ ψ k) →
    (∀ x : A, ∃ i, x ∈ Set.range (ψ i)) ∧ Geo.Tor.IsNormalScheme A ∧ Flat F ∧ (∃ z : A ⟶ Sp ℤ, LocallyOfFiniteType z ∧ Flat z) ∧
      ∀ i, IsPreimmersion ((C i).j ≫ ψ i) ∧ Flat ((C i).j ≫ ψ i) ∧ IsDominant ((C i).j ≫ ψ i) ∧
        QuasiCompact ((C i).j ≫ ψ i) := by
  intro E _ _ _ H D l Xo c I _ R _ a b ω C A F ψ hC hpb hj
  obtain ⟨hβ, hR, hspan⟩ := hC
  have hbo : ∀ i, IsOpenImmersion (spMap (b i)) := fun i => by
    letI := (b i).toAlgebra
    have := (hR i).2.2
    exact IsOpenImmersion.of_isLocalization (a i)
  have hψo : ∀ i, IsOpenImmersion (ψ i) := fun i => MorphismProperty.of_isPullback (hpb i).flip (hbo i)
  have hψq : ∀ i, QuasiCompact (ψ i) := fun i =>
    MorphismProperty.of_isPullback (P := @QuasiCompact) (hpb i).flip inferInstance

  have hcov : ∀ x : A, ∃ i, x ∈ Set.range (ψ i) := by
    intro x
    have : ∃ i, a i ∉ (F x).asIdeal := by
      by_contra hno
      push_neg at hno
      have hle : Ideal.span (Set.range a) ≤ (F x).asIdeal := Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hno i)
      rw [hspan] at hle
      exact (F x).isPrime.ne_top (top_le_iff.1 hle)
    obtain ⟨i, hi⟩ := this
    letI := (b i).toAlgebra
    have := (hR i).2.2
    obtain ⟨y, hy⟩ := (PrimeSpectrum.localization_away_comap_range (R i) (a i)).ge hi
    obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback (hpb i) x y hy.symm
    exact ⟨i, z, hz⟩
  have hdj : ∀ i, IsPreimmersion (C i).j ∧ Flat (C i).j ∧ IsDominant (C i).j ∧ QuasiCompact (C i).j := fun i => by
    obtain ⟨-, -, -, h1, h2, h3, h4⟩ := GlobalTheory.ModelRelCompare.densePart (C i) (hR i).1
    exact ⟨h1, h2, h3, h4⟩
  have hOZ : LocallyOfFiniteType (spMap (algebraMap ℤ (𝓞 c.F))) ∧ Flat (spMap (algebraMap ℤ (𝓞 c.F))) := by
    haveI : FiniteDimensional ℚ c.F := c.fin
    haveI : NumberField c.F := ⟨⟩
    exact ⟨(HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2 (RingHom.finiteType_algebraMap.2 inferInstance),
      (HasRingHomProperty.Spec_iff (P := @Flat)).2 (RingHom.flat_algebraMap_iff.2 inferInstance)⟩
  have hsft : ∀ i, LocallyOfFiniteType (C i).s := fun i => by
    obtain ⟨N, e, he, hs⟩ := (C i).proj
    have := isProper_str (R i) N
    rw [← hs]; infer_instance
  haveI : IsZariskiLocalAtSource @Flat.{0} := HasRingHomProperty.instIsZariskiLocalAtSource
  haveI : IsZariskiLocalAtSource @LocallyOfFiniteType.{0} := HasRingHomProperty.instIsZariskiLocalAtSource
  have hflat : Flat F := of_cover_openImmersions ψ hcov F fun i => by
    rw [(hpb i).w]
    have := (C i).flat
    infer_instance
  refine ⟨hcov, ?_, hflat, ⟨F ≫ spMap (algebraMap ℤ (𝓞 c.F)), ?_, ?_⟩, fun i => ?_⟩
  · intro x
    obtain ⟨i, z, rfl⟩ := hcov x
    obtain ⟨h1, h2⟩ := (C i).normal z
    let e := (asIso ((ψ i).stalkMap z)).commRingCatIsoToRingEquiv
    exact ⟨e.toMulEquiv.isDomain _, IsIntegrallyClosed.of_equiv e.symm⟩
  · refine of_cover_openImmersions ψ hcov _ fun i => ?_
    rw [← Category.assoc, (hpb i).w, Category.assoc]
    have := hOZ.1
    infer_instance
  · have := hOZ.2
    infer_instance
  · obtain ⟨h1, h2, -, h4⟩ := hdj i
    refine ⟨inferInstance, inferInstance, ?_, inferInstance⟩
    refine ⟨fun x => ?_⟩
    rw [mem_closure_iff]
    intro o ho hx
    obtain ⟨k, z, rfl⟩ := hcov x
    have hV : IsOpen ((ψ k) ⁻¹' o) := ho.preimage (ψ k).continuous
    have hd := (hdj k).2.2.1
    obtain ⟨_, hw, w, rfl⟩ := (hd.denseRange).inter_open_nonempty _ hV ⟨z, hx⟩
    refine ⟨((C k).j ≫ ψ k) w, ?_, ?_⟩
    · rw [Scheme.Hom.comp_apply]; exact hw
    · rw [hj k i]; exact ⟨w, rfl⟩
end GlobalTheory.GlueLoc
