-- Prove2me | Definitions.hex_9f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNonzeroLocusFormMap
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNonzeroLocusFormMap
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T10:13:37.710201+00:00
-- url     : https://prove2.me/theorems/9ff506d8-d2f3-5be0-b8f9-a422ea392d16
-- title:
--   Mem Nonzero Locus Form Map
-- statement:
--   Definitions and structural lemmas for Mem Nonzero Locus Form Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemNonzeroLocusFormMap.lean

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_0b.hex_73.Thm_GlobalTheory_Adelic_LinSys_baseHom_ptOver
import Theorems.hex_85.hex_7f.Thm_GlobalTheory_Adelic_LinSys_comp_str
import Theorems.hex_01.hex_51.Thm_GlobalTheory_Adelic_LinSys_coords_spMap_comp
import Theorems.hex_b0.hex_5d.Thm_GlobalTheory_Adelic_LinSys_exists_coords_baseChange
import Theorems.hex_3e.hex_98.Thm_GlobalTheory_Adelic_LinSys_powVal_form
import Theorems.hex_06.hex_d7.Thm_GlobalTheory_Adelic_LinSys_powVal_ne_zero_iff
import Theorems.hex_de.hex_d2.Thm_GlobalTheory_Adelic_projSys_birational
import Theorems.hex_0c.hex_ce.Thm_GlobalTheory_Adelic_projSys_noContract
import Theorems.hex_32.hex_07.Thm_GlobalTheory_Adelic_ptOf_comp
import Theorems.hex_52.hex_84.Thm_GlobalTheory_Adelic_ptOf_resPt
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_4a.hex_cf.Thm_GlobalTheory_HermTools_IsExtension_basis_apply
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_94.hex_7b.Thm_GlobalTheory_ProjSpace_isPullback_baseChange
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
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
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
import Theorems.hex_33.hex_57.Thm_GlobalTheory_Vanishing_ProdChart_mulEquiv_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_97.hex_24.Thm_GlobalTheory_nonzeroLocus_chartSec
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_1a.hex_17.Thm_GlobalTheory_quotientMapCSupSpanLinFormEquiv_mk
import Theorems.hex_58.hex_27.Thm_GlobalTheory_quotientSpanLinFormEquiv_mk
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.AlgChart.restr_source
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HermTools.IsExtension.basis_apply
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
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
attribute [local simp] GlobalTheory.Vanishing.ProdChart.mulEquiv_apply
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
attribute [local simp] GlobalTheory.quotientMapCSupSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.quotientSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.QCoh GlobalTheory.CechPic
namespace GlobalTheory.PosBaseChange
section Dim
variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] [QuasiSober S] [T0Space S] [QuasiSober T] [T0Space T]
  {f : S → T}
section
attribute [local instance low] specializationOrder
theorem dim_eq_krullDim : topologicalKrullDim S = Order.krullDim S :=
  Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := S))
theorem dim_le_of_isClosedMap (hf : IsClosedMap f) (hs : Function.Surjective f) :
    topologicalKrullDim T ≤ topologicalKrullDim S := by
  have key : ∀ a : S, Order.height (f a) ≤ Order.height a := fun a => by
    refine Order.height_le_iff'.2 fun p hp => ?_
    induction p using RelSeries.inductionOn' generalizing a with
    | singleton x => simp
    | snoc p x hx ih =>
      simp only [RelSeries.last_snoc] at hp
      subst hp
      have hx' : p.last < f a := hx
      obtain ⟨a', ha, e⟩ := hf.specializingMap (show f a ⤳ p.last from hx'.le)
      have hlt : a' < a := lt_of_le_of_ne ha fun h => hx'.ne (by rw [← e, h])
      grw [RelSeries.snoc_length, Nat.cast_add, Nat.cast_one, ih a' e.symm]
      exact Order.height_add_one_le hlt
  rw [dim_eq_krullDim, dim_eq_krullDim, Order.krullDim_eq_iSup_height, Order.krullDim_eq_iSup_height]
  refine iSup_le fun b => ?_
  obtain ⟨a, rfl⟩ := hs b
  exact le_iSup_of_le a (WithBot.coe_le_coe.2 (key a))
theorem dim_le_of_isDiscrete (hf : Continuous f) (hd : ∀ y, _root_.IsDiscrete (f ⁻¹' {y})) :
    topologicalKrullDim S ≤ topologicalKrullDim T := by
  rw [dim_eq_krullDim, dim_eq_krullDim]
  refine Order.krullDim_le_of_strictMono f fun a b h => lt_of_le_of_ne (Specializes.map h.le hf) fun e => ?_
  exact h.ne' ((hd (f b)).eq_of_specializes h.le rfl e)
end
theorem dim_image_le (hf : IsClosedMap f) {C : Set S} (hC : IsClosed C) :
    topologicalKrullDim (f '' C) ≤ topologicalKrullDim C := by
  have := hC.isClosedEmbedding_subtypeVal.quasiSober
  have := (hf C hC).isClosedEmbedding_subtypeVal.quasiSober
  refine dim_le_of_isClosedMap (f := Set.imageFactorization f C) (fun A hA => ?_) Set.imageFactorization_surjective
  have := (hf _ (hC.isClosedMap_subtype_val A hA)).preimage (continuous_subtype_val (p := (· ∈ f '' C)))
  convert this using 1
  ext ⟨y, hy⟩
  simp [Set.imageFactorization, Subtype.ext_iff]
theorem dim_image_eq (hc : Continuous f) (hf : IsClosedMap f) (hd : ∀ y, _root_.IsDiscrete (f ⁻¹' {y})) {C : Set S}
    (hC : IsClosed C) : topologicalKrullDim (f '' C) = topologicalKrullDim C := by
  have := hC.isClosedEmbedding_subtypeVal.quasiSober
  have := (hf C hC).isClosedEmbedding_subtypeVal.quasiSober
  refine (dim_image_le hf hC).antisymm (dim_le_of_isDiscrete (f := Set.imageFactorization f C)
    ((hc.comp continuous_subtype_val).subtype_mk _) fun y => ?_)
  have := (hd y.1).preimage (f := (Subtype.val : C → S)) continuous_subtype_val.continuousOn
    Subtype.val_injective
  convert this using 1
  ext ⟨x, hx⟩
  simp [Set.imageFactorization, Subtype.ext_iff]
end Dim
section Nef
variable {k : Type} [Field k] {X Y : Scheme.{0}} [Algebra k Γ(X, ⊤)] {H H' L M : LB X}
end Nef
section Field
variable {k E : Type} [Field k] [Field E] [Algebra k E] [FiniteDimensional k E] {X X' : Scheme.{0}} {f : X ⟶ Sp k}
  {f' : X' ⟶ Sp E} {π : X' ⟶ X} (H : IsPullback π f' f (spMap (algebraMap k E)))
include H
theorem isFinite_proj : IsFinite π :=
  MorphismProperty.of_isPullback H.flip ((IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 inferInstance))
omit [FiniteDimensional k E] in

theorem surjective_proj : Function.Surjective π :=
  have : Surjective (spMap (algebraMap k E)) := ⟨Function.surjective_to_subsingleton _⟩
  have : Surjective π := MorphismProperty.of_isPullback H.flip this
  π.surjective
end Field
end GlobalTheory.PosBaseChange
namespace GlobalTheory.Adelic
open PosBaseChange MvPolynomial
namespace LinSys
variable {k : Type} [Field k] {S : LinSys k} (E : Type) [Field E] [Algebra k E]
theorem baseHom_comp_bcFst {K : Type} [Field K] (x : Sp K ⟶ (S.baseChange E).Y) :
    S.baseHom (x ≫ S.bcFst E) = ((S.baseChange E).baseHom x).comp (algebraMap k E) := by
  refine baseHom_ptOver (S := S) ⟨x ≫ S.bcFst E, ?_⟩
  rw [Category.assoc, (S.isPullback_baseChange E).w, ← Category.assoc, (S.baseChange E).comp_str, ← Spec.map_comp]
  rfl
theorem mem_nonzeroLocus_form_map {d : ℕ} {g : MvPolynomial (Fin S.N) k} (hg : g.IsHomogeneous d)
    (y : (S.baseChange E).Y) : y ∈ nonzeroLocus ((S.baseChange E).form (hg.map (algebraMap k E))) ↔
      S.bcFst E y ∈ nonzeroLocus (S.form hg) := by
  obtain ⟨c, hc, h⟩ := S.exists_coords_baseChange E (resPt y)
  have e := Twist.eval₂Hom_unit_mul (S.baseHom (resPt y ≫ S.bcFst E)) (Units.mk0 c hc)
    (S.coords (resPt y ≫ S.bcFst E)) (mem_polyGrading_natCast.2 hg)
  conv_lhs => rw [← ptOf_resPt y]
  conv_rhs => rw [← ptOf_resPt y, ← ptOf_comp]
  rw [← powVal_ne_zero_iff, ← powVal_ne_zero_iff, S.powVal_form]
  erw [(S.baseChange E).powVal_form (resPt y) (hg.map (algebraMap k E)), h, eval₂_map]
  rw [← baseHom_comp_bcFst]
  exact not_congr ((Eq.congr_left e).trans (Units.mul_right_eq_zero (Units.mk0 c hc ^ (d : ℤ))))
theorem NoContract.baseChange [FiniteDimensional k E] {bd : Set S.Y} (h : S.NoContract bd) :
    (S.baseChange E).NoContract (S.bcFst E ⁻¹' bd) := fun C hC hi hd hb hc => by
  have := isFinite_proj (S.isPullback_baseChange E)
  have hm := (S.bcFst E).isClosedMap
  refine h (S.bcFst E '' C) (hm C hC) (hi.image _ (S.bcFst E).continuous.continuousOn)
    ((dim_image_eq (S.bcFst E).continuous hm (S.bcFst E).isDiscrete_preimage_singleton hC).trans hd)
    (Set.disjoint_image_left.2 hb) ?_
  rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ d g hg
  rw [← mem_nonzeroLocus_form_map, ← mem_nonzeroLocus_form_map]
  exact hc y hy y' hy' d _ _
theorem eq_top_of_factor {Y : Scheme.{0}} {y : Y} (K : Subfield (Y.residueField y)) (w : Sp K ⟶ Y)
    (h : spMap K.subtype ≫ w = resPt y) : K = ⊤ := by
  obtain ⟨⟨z, φ⟩, rfl⟩ := (Scheme.SpecToEquivOfField K Y).symm.surjective w
  simp only [Scheme.SpecToEquivOfField_symm_apply] at h
  obtain rfl : z = y := by
    have := congrArg ptOf h
    rw [ptOf_resPt, ← Category.assoc, ptOf_comp] at this
    exact (Scheme.fromSpecResidueField_apply _ _).symm.trans this
  have h' : Spec.map (φ ≫ CommRingCat.ofHom K.subtype) = Spec.map (𝟙 _) := by
    rw [← cancel_mono (Y.fromSpecResidueField z), Spec.map_comp, Spec.map_id, Category.assoc, Category.id_comp]
    exact h
  refine eq_top_iff.2 fun r _ => ?_
  have := ConcreteCategory.congr_hom (Spec.map_injective h') r
  exact (show ((φ r : K) : Y.residueField z) = r from this) ▸ (φ r).2
theorem Birational.baseChange [IrreducibleSpace (S.baseChange E).Y] (h : S.Birational) :
    (S.baseChange E).Birational := by
  obtain ⟨η, hη, hr⟩ := h
  refine ⟨genericPoint _, genericPoint_spec _, ?_⟩
  set η' := genericPoint (S.baseChange E).Y
  obtain rfl : S.bcFst E η' = η := by
    have := (genericPoint_spec (S.baseChange E).Y).image (S.bcFst E).continuous
    rw [Set.image_univ, (surjective_proj (S.isPullback_baseChange E)).range_eq, closure_univ] at this
    exact this.eq hη
  let τ := ((S.bcFst E).residueFieldMap η').hom
  have hτ : spMap τ ≫ resPt (S.bcFst E η') = resPt η' ≫ S.bcFst E :=
    Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField _ _
  set K := (S.baseChange E).ratioField (resPt η')
  have hE : ∀ a, (S.baseChange E).baseHom (resPt η') a ∈ K := fun a => Subfield.subset_closure (Or.inl ⟨a, rfl⟩)
  have hb : τ.comp (S.baseHom (resPt (S.bcFst E η'))) =
      ((S.baseChange E).baseHom (resPt η')).comp (algebraMap k E) := by
    rw [← baseHom_comp_bcFst, ← hτ]
    refine (baseHom_ptOver (S := S) ⟨spMap τ ≫ resPt (S.bcFst E η'), ?_⟩).symm
    rw [Category.assoc, S.comp_str, ← Spec.map_comp]
    rfl
  have hK : ∀ a, τ a ∈ K := fun a => by
    obtain ⟨c, hc, e⟩ := S.exists_coords_baseChange E (resPt η')
    refine (show S.ratioField (resPt (S.bcFst E η')) ≤ K.comap τ from Subfield.closure_le.2 ?_) (hr.ge trivial)
    rintro _ (⟨a, rfl⟩ | ⟨i, j, rfl⟩)
    · exact Subfield.mem_comap.2 (Set.mem_of_eq_of_mem (RingHom.congr_fun hb a) (hE _))
    · refine Subfield.subset_closure (Or.inr ⟨i, j, ?_⟩)
      rw [e, ← hτ, coords_spMap_comp, map_div₀]
      exact (mul_div_mul_left _ _ hc).symm
  refine eq_top_of_factor K ((S.isPullback_baseChange E).lift
    (spMap (τ.codRestrict K hK) ≫ resPt (S.bcFst E η'))
    (spMap (((S.baseChange E).baseHom (resPt η')).codRestrict K hE)) ?_) ((S.isPullback_baseChange E).hom_ext ?_ ?_)
  · rw [Category.assoc, S.comp_str, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a => Subtype.ext (RingHom.congr_fun hb a)))
  · rw [Category.assoc, IsPullback.lift_fst, ← Category.assoc, ← Spec.map_comp, ← hτ]
    rfl
  · rw [Category.assoc, IsPullback.lift_snd, (S.baseChange E).comp_str, ← Spec.map_comp]
    rfl
end LinSys
theorem Tuple.IsBirationalOffBoundary.baseChange {F : Type} [Field F] [NumberField F] {T : Tuple F}
    (h : T.IsBirationalOffBoundary) (hv : T.IsVariety) (E : Type) [Field E] [NumberField E] [Algebra F E] :
    (T.baseChange E).IsBirationalOffBoundary := by
  have := hv.isIntegral
  have := (hv.baseChange E).isIntegral
  have hl : nonzeroLocus (T.baseChange E).th = T.bcFst E ⁻¹ᵁ nonzeroLocus T.th :=
    nonzeroLocus_chartSec _ T.th fun z _ _ => exists_chart (isLB_lbPow (LB.isLB_pull T.isLB _) _) z
  refine ⟨h.birational.baseChange E, h.noContract.baseChange E, h.one_le, ?_,
    fun y hy hy' => h.th_vanish _ hy (hl.le hy')⟩
  obtain ⟨y, hy⟩ := surjective_proj (T.isPullback_baseChange E) (genericPoint T.Y)
  exact sec_ne_zero_of_mem (x := y) (hl.ge (show T.bcFst E y ∈ _ from hy ▸ (sec_ne_zero_iff _).1 h.th_ne))
end GlobalTheory.Adelic
namespace GlobalTheory.HilbertSamuel.Geo
variable {F : Type} [Field F] [NumberField F] (G : Geo F) (E : Type) [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.HilbertSamuel.Geo


