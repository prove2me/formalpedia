-- Prove2me | Definitions.hex_e9.hex_0f.Def_Dirichlet_Average_ResolventContinuation
-- name    : Dirichlet_Average_ResolventContinuation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T06:32:57.386189+00:00
-- url     : https://prove2.me/theorems/e90f8a5c-26c0-501e-a0a0-42ff2994f766
-- title:
--   Resolvent Continuation
-- statement:
--   Definitions and structural lemmas for Resolvent Continuation, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/ResolventContinuation.lean

module
public import Definitions.hex_2c.hex_e4.Def_Dirichlet_Average_Cauchy
public import Definitions.hex_a0.hex_59.Def_Dirichlet_Average_JointContinuation
public import Theorems.hex_f0.hex_6b.Thm_Complex_mvBeta_ofReal
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_61.hex_32.Thm_Convexity_StdSimplex_continuous_map
public import Theorems.hex_5a.hex_82.Thm_Convexity_StdSimplex_coordinateMeasure_empty
public import Theorems.hex_ca.hex_be.Thm_Convexity_StdSimplex_coordinateMeasure_univ
public import Theorems.hex_68.hex_2c.Thm_Convexity_StdSimplex_coordinateMeasure_univ_unique
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_f4.hex_58.Thm_DirichletTransform_ContDiffNearStdSimplex_continuousOn
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_2c.hex_53.Thm_DirichletTransform_carlsonCauchyKernel_zero
public import Theorems.hex_f0.hex_9c.Thm_DirichletTransform_carlsonEulerPoissonOperator_self
public import Theorems.hex_42.hex_da.Thm_DirichletTransform_dirichletConvergenceRegion_zero
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_ba.hex_60.Thm_DirichletTransform_exists_entire_joint_regDirichletContinuation_kernel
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
attribute [local fun_prop] Convexity.StdSimplex.continuous_map
attribute [local simp] Complex.mvBeta_ofReal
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
attribute [local simp] DirichletTransform.carlsonCauchyKernel_zero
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


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Set Filter Metric
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
def carlsonResolventDomain : Set (ℂ × (ι → ℂ)) :=
  {p | ∀ u ∈ Convexity.StdSimplex.coordinateSet ℝ ι,
    p.1 - carlsonAffineForm p.2 u ≠ 0}
theorem isOpen_carlsonResolventDomain : IsOpen (carlsonResolventDomain (ι := ι)) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  apply (Convexity.StdSimplex.isCompact_coordinateSet ℝ ι).eventually_forall_of_forall_eventually
  intro u hu
  have hc : Continuous (fun q : (ℂ × (ι → ℂ)) × (ι → ℝ) =>
      q.1.1 - carlsonAffineForm q.1.2 q.2) := by
    unfold carlsonAffineForm
    fun_prop
  exact (isOpen_ne_fun hc continuous_const).eventually_mem (hp u hu)
def resolventCoordinates (q : Option ι → ℂ) : ℂ × (ι → ℂ) :=
  (q none, fun i => q (some i))
theorem exists_joint_regCarlsonResolvent (n : ℕ) :
    ∃ H : ((ι → ℂ) × (Option ι → ℂ)) → ℂ,
      AnalyticOnNhd ℂ H (univ ×ˢ (resolventCoordinates ⁻¹' carlsonResolventDomain)) ∧
      ∀ q, resolventCoordinates q ∈ carlsonResolventDomain →
        Set.EqOn (fun b => H (b, q))
          (fun b => regCarlsonResolvent n b (fun i => q (some i)) (q none))
          mvBetaConvergent := by
  let A := fun p : (Option ι → ℂ) × (ι → ℂ) =>
    p.1 none - ∑ i, p.1 (some i) * p.2 i
  have hA : AnalyticOnNhd ℂ A univ := by
    intro p _
    apply AnalyticAt.sub
    · exact ((ContinuousLinearMap.proj none : (Option ι → ℂ) →L[ℂ] ℂ).analyticAt p.1).comp_of_eq
        analyticAt_fst rfl
    · apply Finset.analyticAt_fun_sum
      intro i _
      exact (((ContinuousLinearMap.proj (some i) : (Option ι → ℂ) →L[ℂ] ℂ).analyticAt p.1).comp_of_eq
        analyticAt_fst rfl).mul
        (((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).analyticAt p.2).comp_of_eq
          analyticAt_snd rfl)
  have hU : IsOpen (resolventCoordinates ⁻¹' carlsonResolventDomain (ι := ι)) :=
    isOpen_carlsonResolventDomain.preimage (by unfold resolventCoordinates; fun_prop)
  have hW : IsOpen {p | A p ≠ 0} :=
    isOpen_ne_fun (continuousOn_univ.mp hA.continuousOn) continuous_const
  obtain ⟨H, hH, hHeq⟩ := exists_entire_joint_regDirichletContinuation_kernel hU hW
    (H := fun p => A p ^ (-(n + 1 : ℤ)))
    (fun p hp => (hA p (mem_univ _)).zpow hp)
    (fun q hq u hu => by
      change q none - ∑ i, q (some i) * (u i : ℂ) ≠ 0
      simpa only [carlsonAffineForm, resolventCoordinates, mul_comm] using hq u hu)
  refine ⟨H, hH, ?_⟩
  simpa only [regCarlsonResolvent, regCarlsonDirichletAverage, carlsonAffineForm,
    A, Set.mem_preimage, mul_comm] using hHeq
def continuedRegCarlsonResolvent (n : ℕ) (b z : ι → ℂ) (s : ℂ) : ℂ :=
  (exists_joint_regCarlsonResolvent (ι := ι) n).choose (b, fun i => i.elim s z)
end DirichletTransform
end


