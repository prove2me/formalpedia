-- Prove2me | solution 1 for GlobalTheory.CurveThrough.exists_curve_through_closedPoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T19:46:47.303814+00:00
-- url     : https://prove2.me/submissions/3b6d7a05-838f-485a-b248-4cdbf6826dc5

import Mathlib
import Definitions.hex_20.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimEqOfIsIsoRestrict
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_f5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsValuationSubringLiftOfSpecialFibre
import Definitions.hex_df.hex_44.Def_ReciprocityTheory_CommutativeAlgebra_PolynomialHeights_HeightAddRingKrullDimQuotientMvPolynomialField
import Definitions.hex_09.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedPointSpecializationCurve
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_30.hex_d6.Thm_GlobalTheory_Cartier_formOf_resForm
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_9a.hex_ad.Thm_GlobalTheory_OpenDim_topologicalKrullDim_open
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_QCoh_pointOfPrime_primeIdealOf
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_QCoh_primeIdealOf_pointOfPrime
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_88.hex_86.Thm_GlobalTheory_QCoh_sectionsBaseLinear_apply
import Theorems.hex_1f.hex_5a.Thm_GlobalTheory_QCoh_stalkLinearEquiv_apply
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_QCoh_stalkLinear_add
import Theorems.hex_7a.hex_61.Thm_GlobalTheory_QCoh_stalkLinear_zero
import Theorems.hex_4e.hex_fa.Thm_GlobalTheory_QCoh_structureRingHom_id
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_ae.hex_12.Thm_GlobalTheory_exists_isClosedImmersion_genericPoint
import Theorems.hex_b4.hex_5b.Thm_GlobalTheory_exists_mem_height_map_le_one
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_b2.hex_fa.Thm_GlobalTheory_topologicalKrullDim_eq_of_isEmbedding
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_44.hex_17.Thm_ReciprocityTheory_AnForm_R_WData_isEmbedding
import Theorems.hex_01.hex_17.Thm_ReciprocityTheory_CA_exists_dim_trdeg_field
import Theorems.hex_5d.hex_af.Thm_ReciprocityTheory_CA_height_eq_of_isMaximal_of_trdeg_eq_field
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AlgChart.restr_source
attribute [local simp] GlobalTheory.Cartier.formOf_resForm
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.biprodSectionsEquiv_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.pointOfPrime_primeIdealOf
attribute [local simp] GlobalTheory.QCoh.primeIdealOf_pointOfPrime
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.QCoh.sectionsBaseLinear_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinearEquiv_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinear_add
attribute [local simp] GlobalTheory.QCoh.stalkLinear_zero
attribute [local simp] GlobalTheory.QCoh.structureRingHom_id
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.Twist.zfun_zpowSec
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.coh.disjointEquiv_apply
attribute [local simp] GlobalTheory.coh.sigmaEquiv_lof
attribute [local simp] GlobalTheory.interNumOn_id
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15



set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Topology
open GlobalTheory GlobalTheory.CurveThrough
namespace GlobalTheory.CurveThrough
theorem _root_.solution :
    ∀ (κ : Type) [Field κ] (V : Scheme.{0}) [IsIntegral V] (q : V ⟶ Spec (CommRingCat.of κ))
    [LocallyOfFiniteType q] (x : V) (U : V.Opens), IsClosed ({x} : Set V) → (∃ v, v ∈ U) →
    x ∉ U → ∃ y : V, y ∈ U ∧ y ⤳ x ∧ topologicalKrullDim (closure ({y} : Set V)) = 1 := by
  intro κ _ V _ q _ x U hx hU hxU
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ :=
    V.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  replace hW : IsAffineOpen W := hW
  have : Nonempty W := ⟨⟨x, hxW⟩⟩
  let φ := Spec.preimage (hW.fromSpec ≫ q)
  have hφ : Spec.map φ = hW.fromSpec ≫ q := Spec.map_preimage _
  letI : Algebra κ Γ(V, W) := φ.hom.toAlgebra
  haveI hft : Algebra.FiniteType κ Γ(V, W) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := φ)).mp (hφ ▸ inferInstance)
  haveI : IsNoetherianRing Γ(V, W) := Algebra.FiniteType.isNoetherianRing κ _
  obtain ⟨f, hemb, hfr⟩ : ∃ f : PrimeSpectrum Γ(V, W) → V, IsOpenEmbedding f ∧ Set.range f = W :=
    ⟨hW.fromSpec, hW.fromSpec.isOpenEmbedding, hW.range_fromSpec⟩
  obtain ⟨pt, hpt⟩ : ∃ pt : PrimeSpectrum Γ(V, W), f pt = x := by
    rw [← Set.mem_range, hfr]; exact hxW
  have hmax : pt.asIdeal.IsMaximal := by
    rw [← PrimeSpectrum.isClosed_singleton_iff_isMaximal]
    have e : ({pt} : Set (PrimeSpectrum Γ(V, W))) = f ⁻¹' {x} := by
      ext z
      simp only [Set.mem_singleton_iff, Set.mem_preimage, ← hpt]
      exact hemb.injective.eq_iff.symm
    rw [e]
    exact hx.preimage hemb.continuous
  have hgen := genericPoint_spec V
  have hηU : genericPoint V ∈ U := (hgen.mem_open_set_iff U.isOpen).mpr
    (by obtain ⟨v, hv⟩ := hU; exact ⟨v, trivial, hv⟩)
  have hηW : genericPoint V ∈ W := (hgen.mem_open_set_iff W.isOpen).mpr ⟨x, trivial, hxW⟩
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : PrimeSpectrum Γ(V, W), f p₀ = genericPoint V := by
    rw [← Set.mem_range, hfr]; exact hηW
  have hp₀le : p₀.asIdeal ≤ pt.asIdeal := by
    show p₀ ≤ pt
    rw [PrimeSpectrum.le_iff_specializes, ← hemb.isInducing.specializes_iff, hp₀, hpt]
    exact hgen.specializes (Set.mem_univ x)
  obtain ⟨q', hq'U, hqm, h1⟩ := GlobalTheory.exists_mem_height_map_le_one pt.asIdeal
    (U := f ⁻¹' (U : Set V)) (U.isOpen.preimage hemb.continuous)
    ⟨p₀, by rw [Set.mem_preimage, hp₀]; exact hηU, hp₀le⟩
  have hsurj := Ideal.Quotient.mk_surjective (I := q'.asIdeal)
  have hmax' : (pt.asIdeal.map (Ideal.Quotient.mk q'.asIdeal)).IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le hsurj (by simpa using hqm)
  have h2 : (pt.asIdeal.map (Ideal.Quotient.mk q'.asIdeal)).height ≠ 0 := by
    rw [Ne, Ideal.height_eq_zero_iff, IsDomain.minimalPrimes_eq_singleton_bot,
      Set.mem_singleton_iff]
    intro e
    have hle : pt.asIdeal ≤ q'.asIdeal := fun a ha => by
      have := Ideal.mem_map_of_mem (Ideal.Quotient.mk q'.asIdeal) ha
      rwa [e, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at this
    have hq : q' = pt := PrimeSpectrum.ext (le_antisymm hqm hle)
    apply hxU
    rw [← hpt, ← hq]
    exact hq'U
  have h3 := le_antisymm h1 (Order.one_le_iff_ne_zero.2 h2)
  obtain ⟨s, hs1, hs2⟩ := ReciprocityTheory.CA.exists_dim_trdeg_field (K := κ) (A := Γ(V, W) ⧸ q'.asIdeal)
  have h4 := ReciprocityTheory.CA.height_eq_of_isMaximal_of_trdeg_eq_field s hs2
    (pt.asIdeal.map (Ideal.Quotient.mk q'.asIdeal))
  rw [h3] at h4
  have h5 : s = 1 := by exact_mod_cast h4.symm
  have hdim : ringKrullDim (Γ(V, W) ⧸ q'.asIdeal) = 1 := by rw [hs1, h5]; rfl
  refine ⟨f q', hq'U, ?_, ?_⟩
  · rw [← hpt]
    exact ((PrimeSpectrum.le_iff_specializes _ _).mp hqm).map hemb.continuous
  set y := f q' with hy
  obtain ⟨Z, i, hi, hZ, hgenZ⟩ := GlobalTheory.exists_isClosedImmersion_genericPoint y
  have hrange : Set.range i = closure ({y} : Set V) := by
    have h₁ := (genericPoint_spec Z).image i.continuous
    rw [Set.image_univ, i.isClosedEmbedding.isClosed_range.closure_eq, hgenZ] at h₁
    exact (isGenericPoint_def.mp h₁).symm
  have hyW : y ∈ W := by
    show y ∈ (W : Set V)
    rw [← hfr]; exact ⟨q', rfl⟩
  have hηZ : genericPoint Z ∈ (i ⁻¹ᵁ W : Z.Opens) := by
    show i (genericPoint Z) ∈ W
    rw [hgenZ]; exact hyW
  have d1 : topologicalKrullDim (closure ({y} : Set V)) = topologicalKrullDim Z :=
    GlobalTheory.topologicalKrullDim_eq_of_isEmbedding i.isClosedEmbedding.isEmbedding hrange
  have d2 : topologicalKrullDim ((i ⁻¹ᵁ W : Z.Opens) : Set Z) = topologicalKrullDim Z :=
    GlobalTheory.OpenDim.topologicalKrullDim_open κ (i ≫ q) (i ⁻¹ᵁ W) ⟨_, hηZ⟩
  have d3 : topologicalKrullDim (closure ({y} : Set V) ∩ W : Set V) =
      topologicalKrullDim ((i ⁻¹ᵁ W : Z.Opens) : Set Z) := by
    refine GlobalTheory.topologicalKrullDim_eq_of_isEmbedding
      (i.isClosedEmbedding.isEmbedding.comp IsEmbedding.subtypeVal) ?_
    rw [Set.range_comp, Subtype.range_coe, ← hrange]
    ext v; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, rfl⟩, hz⟩
    · rintro ⟨⟨z, rfl⟩, hz⟩; exact ⟨z, hz, rfl⟩
  have d4 : topologicalKrullDim (closure ({y} : Set V) ∩ W : Set V) =
      topologicalKrullDim (PrimeSpectrum (Γ(V, W) ⧸ q'.asIdeal)) := by
    refine GlobalTheory.topologicalKrullDim_eq_of_isEmbedding
      (hemb.isEmbedding.comp (PrimeSpectrum.isClosedEmbedding_comap_of_surjective _
        (Ideal.Quotient.mk q'.asIdeal) hsurj).isEmbedding) ?_
    rw [Set.range_comp, range_comap_of_surjective (f := Ideal.Quotient.mk q'.asIdeal) (hf := hsurj), Ideal.mk_ker]
    ext v; constructor
    · rintro ⟨p, hp, rfl⟩
      have hle : q' ≤ p := (PrimeSpectrum.mem_zeroLocus _ _).mp hp
      refine ⟨specializes_iff_mem_closure.mp
        (((PrimeSpectrum.le_iff_specializes q' p).mp hle).map hemb.continuous), ?_⟩
      rw [← hfr]; exact ⟨p, rfl⟩
    · rintro ⟨hv, hvW⟩
      rw [← hfr] at hvW
      obtain ⟨p, rfl⟩ := hvW
      refine ⟨p, ?_, rfl⟩
      have h := hemb.isInducing.specializes_iff.mp (specializes_iff_mem_closure.mpr hv)
      exact (PrimeSpectrum.mem_zeroLocus _ _).mpr ((PrimeSpectrum.le_iff_specializes _ _).mpr h)
  rw [d1, ← d2, ← d3, d4, PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, hdim]
end GlobalTheory.CurveThrough
