-- Prove2me | solution 1 for DirichletTransform.newtonTaylor_sum_add_remainder
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:58:30.809227+00:00
-- url     : https://prove2.me/submissions/589635bf-ff38-45ed-8988-2a1f63dd7dd4

module
public import Definitions.hex_4e.hex_8d.Def_Dirichlet_Average_Deriv
public import Definitions.hex_c7.hex_7b.Def_Dirichlet_Average_Real
public import Definitions.hex_6c.hex_e8.Def_StdSimplexMeasure_SimplexFTC
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Definitions.hex_ba.hex_c1.Def_Dirichlet_Average_NewtonTaylor
public import Theorems.hex_15.hex_1e.Thm_DirichletTransform_carlsonDividedDifference_snoc_snoc_comm
public import Theorems.hex_9f.hex_20.Thm_DirichletTransform_carlsonDividedDifference_zero
public import Theorems.hex_57.hex_05.Thm_DirichletTransform_newtonBasis_zero
public import Theorems.hex_b8.hex_fd.Thm_DirichletTransform_newtonBasis_prepend
public import Theorems.hex_be.hex_3a.Thm_DirichletTransform_newtonBasis_snoc
public import Theorems.hex_49.hex_7d.Thm_DirichletTransform_newtonPrecedingNodes_init_castSucc
public import Theorems.hex_05.hex_47.Thm_DirichletTransform_newtonPrefix_init_castSucc
public import Theorems.hex_aa.hex_c5.Thm_DirichletTransform_newtonPrecedingNodes_last
public import Theorems.hex_45.hex_e4.Thm_DirichletTransform_newtonPrefix_last
public import Theorems.hex_c7.hex_e5.Thm_DirichletTransform_carlsonDividedDifference_sub
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_5a.hex_82.Thm_Convexity_StdSimplex_coordinateMeasure_empty
public import Theorems.hex_ca.hex_be.Thm_Convexity_StdSimplex_coordinateMeasure_univ
public import Theorems.hex_68.hex_2c.Thm_Convexity_StdSimplex_coordinateMeasure_univ_unique
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_f0.hex_9c.Thm_DirichletTransform_carlsonEulerPoissonOperator_self
public import Theorems.hex_42.hex_da.Thm_DirichletTransform_dirichletConvergenceRegion_zero
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_df.hex_3d.Thm_DirichletTransform_regDirichletMonomialTransform_zero
public import Theorems.hex_9e.hex_1b.Thm_DirichletTransform_stdSimplexCoordMap_face_apply_self
public import Theorems.hex_52.hex_1e.Thm_DirichletTransform_stdSimplexTangentVector_self
public import Theorems.hex_2b.hex_49.Thm_DirichletTransform_sum_addDirichletUnit
public import Theorems.hex_63.hex_a0.Thm_DirichletTransform_sum_stdSimplexTangentVector
public import Theorems.hex_21.hex_1b.Thm_MeasurableEquiv_piFinSnoc_apply
public import Theorems.hex_ca.hex_45.Thm_MeasurableEquiv_piFinSnoc_symm_apply
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
attribute [local simp] Convexity.StdSimplex.coe_equivFreeCoords_symm_apply
attribute [local simp] Convexity.StdSimplex.coe_homeomorphFreeCoords_symm
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_empty
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_univ
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_univ_unique
attribute [local simp] Convexity.StdSimplex.coordinates_homeomorphFreeCoords
attribute [local simp] Convexity.StdSimplex.coordinates_map
attribute [local simp] Convexity.StdSimplex.weights_equivFreeCoords_apply
attribute [local simp] Convexity.StdSimplex.weights_map_eq_stdSimplexAggregate
attribute [local simp] DirichletTransform.carlsonAffineForm_perm
attribute [local simp] DirichletTransform.carlsonEulerPoissonOperator_self
attribute [local simp] DirichletTransform.dirichletConvergenceRegion_zero
attribute [local simp] DirichletTransform.eval_carlsonAffinePolynomial
attribute [local simp] DirichletTransform.eval_carlsonPowerPolynomial
attribute [local simp] DirichletTransform.regDirichletMonomialTransform_zero
attribute [local simp] DirichletTransform.stdSimplexCoordMap_face_apply_self
attribute [local simp] DirichletTransform.stdSimplexTangentVector_self
attribute [local simp] DirichletTransform.sum_addDirichletUnit
attribute [local simp] DirichletTransform.sum_stdSimplexTangentVector
attribute [local simp] MeasurableEquiv.piFinSnoc_apply
attribute [local simp] MeasurableEquiv.piFinSnoc_symm_apply
attribute [local simp] MeasureTheory.Measure.stdSimplexMeasure_stdSimplex
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff


attribute [local simp] DirichletTransform.carlsonDividedDifference_zero
attribute [local simp] DirichletTransform.newtonBasis_zero
attribute [local simp] DirichletTransform.newtonBasis_prepend
attribute [local simp] DirichletTransform.newtonBasis_snoc
attribute [local simp] DirichletTransform.newtonPrecedingNodes_init_castSucc
attribute [local simp] DirichletTransform.newtonPrefix_init_castSucc
attribute [local simp] DirichletTransform.newtonPrecedingNodes_last
attribute [local simp] DirichletTransform.newtonPrefix_last

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    {Ω : Set ℂ} (hΩopen : IsOpen Ω) (hΩconv : Convex ℝ Ω)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Ω)
    (z : Fin p → ℂ) (hz : Set.range z ⊆ Ω) {x : ℂ} (hx : x ∈ Ω) :
    f x =
      (∑ n : Fin p, carlsonDividedDifference n f (newtonPrefix z n) *
        newtonBasis (newtonPrecedingNodes z n) x) +
      carlsonDividedDifference p f (Fin.snoc z x) * newtonBasis z x := by
  induction p with
  | zero =>
      simpa [newtonBasis, carlsonDividedDifference_zero, Fin.snoc]
  | succ p ih =>
      let z₀ : Fin p → ℂ := Fin.init z
      let a : ℂ := z (Fin.last p)
      have hza : z = Fin.snoc z₀ a := by
        simpa [z₀, a] using (Fin.snoc_init_self z).symm
      have hz₀ : Set.range z₀ ⊆ Ω := by
        rintro w ⟨i, rfl⟩
        exact hz ⟨Fin.castSucc i, rfl⟩
      have ha : a ∈ Ω := hz ⟨Fin.last p, rfl⟩
      have hih := ih z₀ hz₀
      rw [hza]
      rw [hih]
      rw [Fin.sum_univ_castSucc]
      simp only [newtonPrefix_init_castSucc, newtonPrecedingNodes_init_castSucc,
        newtonPrefix_last, newtonPrecedingNodes_last, Fin.init_snoc,
        Fin.val_castSucc, Fin.val_last]
      rw [newtonBasis_snoc]
      have hrec := carlsonDividedDifference_sub hΩopen hΩconv hf z₀ hz₀ hx ha
      rw [carlsonDividedDifference_snoc_snoc_comm] at hrec
      linear_combination newtonBasis z₀ x * hrec
end DirichletTransform
