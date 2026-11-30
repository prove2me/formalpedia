-- Prove2me | solution 1 for DirichletTransform.exists_joint_regDirichletContinuation_kernel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:07:13.386627+00:00
-- url     : https://prove2.me/submissions/2a24bd64-04c8-438c-b242-84ccaf53c312

module
public import Definitions.hex_d1.hex_b5.Def_Dirichlet_Transform
public import Definitions.hex_7a.hex_3b.Def_Dirichlet_Complex_Parametric
public import Definitions.hex_61.hex_b8.Def_Dirichlet_Transform_Parametric
public import Theorems.hex_f7.hex_43.Thm_DirichletTransform_contDiffNearStdSimplex_complexKernel
public import Theorems.hex_e3.hex_53.Thm_DirichletTransform_analyticOnNhd_shiftedComplexKernelIntegral
public import Theorems.hex_f3.hex_d7.Thm_DirichletTransform_shiftedComplexKernelIntegral_eq
public import Theorems.hex_ed.hex_6b.Thm_Complex_isOpen_mvBetaConvergent
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_5a.hex_82.Thm_Convexity_StdSimplex_coordinateMeasure_empty
public import Theorems.hex_ca.hex_be.Thm_Convexity_StdSimplex_coordinateMeasure_univ
public import Theorems.hex_68.hex_2c.Thm_Convexity_StdSimplex_coordinateMeasure_univ_unique
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_f4.hex_58.Thm_DirichletTransform_ContDiffNearStdSimplex_continuousOn
public import Theorems.hex_42.hex_da.Thm_DirichletTransform_dirichletConvergenceRegion_zero
public import Theorems.hex_26.hex_7d.Thm_DirichletTransform_isPreconnected_dirichletConvergenceRegion
public import Theorems.hex_f2.hex_30.Thm_DirichletTransform_mvBetaConvergent_subset_dirichletConvergenceRegion
public import Theorems.hex_ee.hex_92.Thm_DirichletTransform_powerPartitionDenom_ne_zero
public import Theorems.hex_a6.hex_50.Thm_DirichletTransform_regDirichletIntegral_power_partition
public import Theorems.hex_df.hex_3d.Thm_DirichletTransform_regDirichletMonomialTransform_zero
public import Theorems.hex_6e.hex_35.Thm_DirichletTransform_shiftList_count
public import Theorems.hex_00.hex_b2.Thm_DirichletTransform_shiftList_length
public import Theorems.hex_9e.hex_1b.Thm_DirichletTransform_stdSimplexCoordMap_face_apply_self
public import Theorems.hex_52.hex_1e.Thm_DirichletTransform_stdSimplexTangentVector_self
public import Theorems.hex_63.hex_a0.Thm_DirichletTransform_sum_stdSimplexTangentVector
public import Theorems.hex_21.hex_1b.Thm_MeasurableEquiv_piFinSnoc_apply
public import Theorems.hex_ca.hex_45.Thm_MeasurableEquiv_piFinSnoc_symm_apply
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_da.hex_43.Thm_ProbabilityTheory_regDirichletIntegral_analyticOn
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
attribute [local simp] DirichletTransform.dirichletConvergenceRegion_zero
attribute [local simp] DirichletTransform.regDirichletMonomialTransform_zero
attribute [local simp] DirichletTransform.stdSimplexCoordMap_face_apply_self
attribute [local simp] DirichletTransform.stdSimplexTangentVector_self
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
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter Metric
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
namespace DirichletTransform
theorem _root_.solution
    (N : ℕ) {U : Set (κ → ℂ)} (hU : IsOpen U)
    {W : Set ((κ → ℂ) × (ι → ℂ))} (hWo : IsOpen W)
    {H : ((κ → ℂ) × (ι → ℂ)) → ℂ} (hH : AnalyticOnNhd ℂ H W)
    (hW : ∀ z ∈ U, ∀ u ∈ Convexity.StdSimplex.coordinateSet ℝ ι,
      (z, fun i => (u i : ℂ)) ∈ W) :
    ∃ F : ((ι → ℂ) × (κ → ℂ)) → ℂ,
      AnalyticOnNhd ℂ F (dirichletConvergenceRegion N ×ˢ U) ∧
      ∀ z ∈ U, Set.EqOn (fun b => F (b, z))
        (fun b => regDirichletIntegral b (fun u => H (z, fun i => (u i : ℂ)))) mvBetaConvergent := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨fun _ => 0, analyticOnNhd_const, ?_⟩
    intro z hz b hb
    simp [regDirichletIntegral, stdSimplexMeasure_empty]
  let L := (Fintype.card ι - 1) * N
  let M := L + N
  let d := fun p : (κ → ℂ) × (ι → ℂ) => ∑ i, p.2 i ^ M
  have hd : AnalyticOnNhd ℂ d univ := by
    intro p _
    apply Finset.analyticAt_fun_sum
    intro i _
    exact (((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).analyticAt p.2).comp_of_eq
      analyticAt_snd rfl).pow M
  let V := W ∩ {p | d p ≠ 0}
  have hV : IsOpen V := hWo.inter
    (isOpen_ne_fun (continuousOn_univ.mp hd.continuousOn) continuous_const)
  let J := fun p => H p / d p
  have hJ : AnalyticOnNhd ℂ J V :=
    (hH.mono inter_subset_left).div (hd.mono (subset_univ _)) (fun _ hp => hp.2)
  have hVK : ∀ z ∈ U, ∀ u ∈ Convexity.StdSimplex.coordinateSet ℝ ι,
      (z, fun i => (u i : ℂ)) ∈ V := by
    intro z hz u hu
    exact ⟨hW z hz u hu, powerPartitionDenom_ne_zero M hu⟩
  let F := fun p : (ι → ℂ) × (κ → ℂ) => ∑ i, (ascPochhammer ℂ M).eval (p.1 i) *
    shiftedComplexKernelIntegral i (shiftList i N) J (p.1 + Pi.single i (M : ℂ), p.2)
  have hF : AnalyticOnNhd ℂ F (dirichletConvergenceRegion N ×ˢ U) := by
    intro p hp
    apply Finset.analyticAt_fun_sum
    intro i _
    have hbi : p.1 + Pi.single i (M : ℂ) ∈ shiftRegion i (shiftList i N) := by
      constructor
      · simp only [shiftList_length, Pi.add_apply, Pi.single_eq_same, add_re, natCast_re]
        have hi := hp.1 i
        dsimp [M, L]
        push_cast
        linarith
      · intro j
        simp only [Pi.add_apply, Pi.single_eq_of_ne j.property, add_zero, shiftList_count]
        have hj := hp.1 j
        linarith
    have hpoly : AnalyticAt ℂ (fun p : (ι → ℂ) × (κ → ℂ) =>
        (ascPochhammer ℂ M).eval (p.1 i)) p :=
      ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (ascPochhammer ℂ M)) _ (mem_univ _)).comp_of_eq
        (((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).analyticAt p.1).comp_of_eq analyticAt_fst rfl) rfl
    exact hpoly.mul (((analyticOnNhd_shiftedComplexKernelIntegral hU hJ hVK i (shiftList i N))
      (p.1 + Pi.single i (M : ℂ), p.2) ⟨hbi, hp.2⟩).comp_of_eq
        ((analyticAt_fst.add analyticAt_const).prod analyticAt_snd) rfl)
  refine ⟨F, hF, ?_⟩
  intro z hz
  have hFb : AnalyticOnNhd ℂ (fun b => F (b, z)) mvBetaConvergent := by
    intro b hb
    exact (hF _ ⟨mvBetaConvergent_subset_dirichletConvergenceRegion N hb, hz⟩).comp_of_eq
      (analyticAt_id.prod analyticAt_const) rfl
  have hf := contDiffNearStdSimplex_complexKernel hWo hH z (hW z hz) 0
  have hnative := isOpen_mvBetaConvergent.analyticOn_iff_analyticOnNhd.mp
    (regDirichletIntegral_analyticOn hf.continuousOn)
  let b₀ : ι → ℂ := fun _ => (L + 3 : ℕ)
  have hb₀ : b₀ ∈ mvBetaConvergent := by intro i; simp [b₀]; positivity
  apply hFb.eqOn_of_preconnected_of_eventuallyEq hnative
    (by simpa using isPreconnected_dirichletConvergenceRegion (ι := ι) 0) hb₀
  have hev : ∀ᶠ b : ι → ℂ in nhds b₀, ∀ i, (L : ℝ) + 2 < (b i).re := by
    apply Filter.eventually_all.mpr
    intro i
    apply (isOpen_lt (continuous_const : Continuous fun _ : ι → ℂ => (L : ℝ) + 2)
      (Complex.continuous_re.comp (continuous_apply i))).eventually_mem
    dsimp [b₀]
    simp only [Nat.cast_add, Nat.cast_ofNat]
    linarith
  filter_upwards [hev] with b hb
  have hbpos : b ∈ mvBetaConvergent := by
    intro i
    have := hb i
    have := Nat.cast_nonneg (α := ℝ) L
    linarith
  change (∑ i, (ascPochhammer ℂ M).eval (b i) *
    shiftedComplexKernelIntegral i (shiftList i N) J (b + Pi.single i (M : ℂ), z)) = _
  rw [regDirichletIntegral_power_partition hbpos hf.continuousOn M]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply shiftedComplexKernelIntegral_eq hV hJ z (hVK z hz) i (shiftList i N)
  intro k
  rw [shiftList_length]
  by_cases hki : k = i
  · subst k
    simp only [Pi.add_apply, Pi.single_eq_same, add_re, natCast_re]
    have := hb i
    have := Nat.cast_nonneg (α := ℝ) M
    change (L : ℝ) + 2 < (b i).re + M
    linarith
  · simpa only [Pi.add_apply, Pi.single_eq_of_ne hki, add_zero] using hb k
end DirichletTransform
