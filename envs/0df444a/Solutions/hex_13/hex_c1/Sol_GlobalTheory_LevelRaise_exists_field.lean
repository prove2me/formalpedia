-- Prove2me | solution 1 for GlobalTheory.LevelRaise.exists_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:01:44.021352+00:00
-- url     : https://prove2.me/submissions/844982e1-8d17-4d2e-9f50-1dcf79c8ff5b

import Mathlib
import Definitions.hex_51.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecMulMapEqZero
import Definitions.hex_61.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsEqNsmul
import Definitions.hex_05.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPatOfObj
import Definitions.hex_43.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TorsionRationalOverFiniteExtensionLevelStructure
import Definitions.hex_42.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushInvertibleIffOfIsReduced
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Definitions.hex_f5.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelExistsAfterBaseChange
import Theorems.hex_4f.hex_d2.Thm_GlobalTheory_LevelRaise_exists_eq_comp
import Theorems.hex_a9.hex_e6.Thm_GlobalTheory_LevelRaise_exists_finite_set
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_07.hex_92.Thm_GlobalTheory_GeomPointSections_PullRel_smul
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_23.Thm_GlobalTheory_TorsionRat_sp_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.CM GlobalTheory.FlatDegreeCompare
open GlobalTheory GlobalTheory.LevelRaise
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {B : Type} [CommRing B] {b : Base l B} {S : Scheme.{0}} {s : S ⟶ Sp B}
namespace GlobalTheory.LevelRaise
theorem _root_.solution {k : Type} [Field k] [NumberField k] {s : Sp k ⟶ Sp B} (o : Obj D l b s) {M : ℕ} (hM : 0 < M)
    (σ : k →+* ℂ) (C : IntermediateField ℚ ℂ) [FiniteDimensional ℚ C] :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : k →+* L) (j : C →+* L) (σ' : L →+* ℂ),
      σ'.comp i = σ ∧ (∀ c, σ' (j c) = c) ∧
      ∀ w : Over.mk (spMap σ' ≫ spMap i) ⟶ o.t.G, w ^ M = 1 →
        ∃ q : Sp L ⟶ o.t.G.left, q ≫ o.t.G.hom = spMap i ∧ spMap σ' ≫ q = w.left := by
  letI : Algebra k ℂ := σ.toAlgebra
  let F := algebraicClosure k ℂ
  haveI : IsAlgClosed F := (algebraicClosure.isAlgClosure k ℂ).isAlgClosed
  have hC : ∀ c : C, (c : ℂ) ∈ F := fun c => by
    rw [mem_algebraicClosure_iff]
    have h1 : IsAlgebraic ℚ (c : ℂ) :=
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).algHom C.val
    exact h1.tower_top k
  let g : C →+* F := (C.val : C →+* ℂ).codRestrict F hC
  obtain ⟨T, hT, hT'⟩ := exists_finite_set o hM (K := k) (F := F) (𝟙 _)
  obtain ⟨U, hU⟩ := (Module.Finite.fg_top (R := ℚ) (M := C))
  let T' : Set F := T ∪ g '' U
  haveI : Finite T' := (hT.union (U.finite_toSet.image g)).to_subtype
  let L := IntermediateField.adjoin k T'
  haveI : FiniteDimensional k L :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hg : ∀ c, g c ∈ L := fun c => by
    have hc : c ∈ Submodule.span ℚ (U : Set C) := hU ▸ Submodule.mem_top
    induction hc using Submodule.span_induction with
    | mem x hx => exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨x, hx, rfl⟩)
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul q x _ hx =>
      rw [Rat.smul_def, map_mul, map_ratCast]
      exact mul_mem (SubfieldClass.ratCast_mem L q) hx
  refine ⟨L, inferInstance, NumberField.of_module_finite k L, algebraMap k L, g.codRestrict L hg,
    (algebraMap F ℂ).comp (algebraMap L F), rfl, fun c => rfl, fun w hw => ?_⟩
  let g₂ : Over.mk (spMap ((algebraMap F ℂ).comp (algebraMap L F)) ≫ spMap (algebraMap k L)) ⟶
      Over.mk (spMap (algebraMap k F) ≫ 𝟙 _) := Over.homMk (spMap (algebraMap F ℂ)) (by
    change spMap (algebraMap F ℂ) ≫ spMap (algebraMap k F) ≫ 𝟙 _ =
      spMap ((algebraMap F ℂ).comp (algebraMap L F)) ≫ spMap (algebraMap k L)
    rw [Category.comp_id, TorsionRat.sp_comp, TorsionRat.sp_comp]
    rfl)
  obtain ⟨a, ha, ha'⟩ := exists_eq_comp o hM (algebraMap F ℂ) g₂ rfl w hw
  obtain ⟨q, hq⟩ := hT' L (Set.subset_union_left.trans (IntermediateField.subset_adjoin _ _)) a ha
  refine ⟨q.left, (Over.w q).trans (Category.comp_id _), ?_⟩
  have h1 : spMap (algebraMap F ℂ) ≫ a.left = w.left := congrArg CommaMorphism.left ha'
  rw [← h1, ← hq, ← TorsionRat.sp_comp, Category.assoc]
end GlobalTheory.LevelRaise
