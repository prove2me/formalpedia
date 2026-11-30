-- Prove2me | solution 1 for DirichletTransform.exists_regDirichletContinuation_of_contDiffNear
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:39:48.994916+00:00
-- url     : https://prove2.me/submissions/2468e1e1-67d2-4ecb-a0f9-4e7d5f692f8c

module
public import Definitions.hex_08.hex_26.Def_Dirichlet_Complex_Analytic
public import Definitions.hex_c9.hex_d0.Def_Dirichlet_Polynomial
public import Definitions.hex_c8.hex_6e.Def_StdSimplexMeasure_Smooth
public import Definitions.hex_26.hex_88.Def_Dirichlet_IntegrationByParts
public import Definitions.hex_43.hex_cd.Def_Pochhammer_IncompleteMellin
public import Mathlib.Analysis.Analytic.Uniqueness
public import Definitions.hex_d1.hex_b5.Def_Dirichlet_Transform
public import Theorems.hex_42.hex_da.Thm_DirichletTransform_dirichletConvergenceRegion_zero
public import Theorems.hex_f2.hex_30.Thm_DirichletTransform_mvBetaConvergent_subset_dirichletConvergenceRegion
public import Theorems.hex_bd.hex_37.Thm_DirichletTransform_exists_regDirichletContinuation_of_isEmpty
public import Theorems.hex_26.hex_7d.Thm_DirichletTransform_isPreconnected_dirichletConvergenceRegion
public import Theorems.hex_de.hex_26.Thm_DirichletTransform_shiftRegion_cons
public import Theorems.hex_00.hex_b2.Thm_DirichletTransform_shiftList_length
public import Theorems.hex_6e.hex_35.Thm_DirichletTransform_shiftList_count
public import Theorems.hex_a6.hex_50.Thm_DirichletTransform_regDirichletIntegral_power_partition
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
public import Theorems.hex_cf.hex_02.Thm_DirichletTransform_ContDiffNearStdSimplex_of_le
public import Theorems.hex_9d.hex_44.Thm_DirichletTransform_ContDiffNearStdSimplex_tangentDeriv
public import Theorems.hex_f1.hex_d9.Thm_DirichletTransform_contDiffNear_div_powerPartitionDenom
public import Theorems.hex_02.hex_b6.Thm_DirichletTransform_regDirichletIntegral_tangent_ibp
public import Theorems.hex_df.hex_3d.Thm_DirichletTransform_regDirichletMonomialTransform_zero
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


attribute [local simp] DirichletTransform.dirichletConvergenceRegion_zero
section
open Complex MeasureTheory ProbabilityTheory MeasureTheory.Measure Set
open scoped Classical Topology
@[expose] public section
noncomputable section DirichletTransform
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
private theorem analyticOnNhd_shiftedDirichletIntegral (i : ι)
    (l : List {j : ι // j ≠ i}) {f : (ι → ℝ) → ℂ}
    (hf : ContDiffNearStdSimplex l.length f) :
    AnalyticOnNhd ℂ (fun b => shiftedDirichletIntegral i l b f) (shiftRegion i l) := by
  induction l generalizing f with
  | nil =>
      intro b hb
      have hb' : b ∈ mvBetaConvergent := by
        intro j
        by_cases hji : j = i
        · subst j; simpa [shiftRegion] using hb.1
        · simpa using hb.2 ⟨j, hji⟩
      exact (isOpen_mvBetaConvergent.analyticOn_iff_analyticOnNhd.mp
        (regDirichletIntegral_analyticOn hf.continuousOn)) b hb'
  | cons j l ih =>
      have hf' : ContDiffNearStdSimplex (l.length + 1) f := hf
      have h0 := ih (hf'.of_le (Nat.le_succ _))
      have h1 := ih (hf'.tangentDeriv j i)
      intro b hb
      obtain ⟨hb0, hb1⟩ := shiftRegion_cons i j l hb
      exact ((h0 _ hb0).comp_of_eq
        ((analyticAt_id.add analyticAt_const).sub analyticAt_const) rfl).sub
        ((h1 _ hb1).comp_of_eq (analyticAt_id.add analyticAt_const) rfl)
private theorem shiftedDirichletIntegral_eq (i : ι) (l : List {j : ι // j ≠ i})
    {f : (ι → ℝ) → ℂ} (hf : ContDiffNearStdSimplex l.length f)
    {b : ι → ℂ} (hb : ∀ k, (l.length : ℝ) + 2 < (b k).re) :
    shiftedDirichletIntegral i l b f = regDirichletIntegral b f := by
  induction l generalizing f b with
  | nil => rfl
  | cons j l ih =>
      have hf' : ContDiffNearStdSimplex (l.length + 1) f := hf
      have hdf := hf'.tangentDeriv j i
      have hshift (k : ι) : (l.length : ℝ) + 2 < ((b + Pi.single (j : ι) 1 : ι → ℂ) k).re := by
        have hk := hb k
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hk
        by_cases hkj : k = j
        · subst k; simp; linarith
        · simpa [Pi.single_eq_of_ne hkj] using (by linarith : (l.length : ℝ) + 2 < (b k).re)
      have hshift' (k : ι) :
          (l.length : ℝ) + 2 < ((b + Pi.single (j : ι) 1 - Pi.single i 1 : ι → ℂ) k).re := by
        by_cases hki : k = i
        · subst k
          have hk := hb i
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hk
          simp [Pi.single_eq_of_ne j.property.symm]
          linarith
        · simpa [Pi.single_eq_of_ne hki] using hshift k
      rw [shiftedDirichletIntegral, ih (hf'.of_le (Nat.le_succ _)) hshift', ih hdf hshift]
      have hdiff : ∀ u ∈ Convexity.StdSimplex.coordinateSet ℝ ι, DifferentiableAt ℝ f u := by
        obtain ⟨U, hU, hsub, hfU⟩ := hf'
        intro u hu
        exact (hfU.contDiffAt (hU.mem_nhds (hsub hu))).differentiableAt (by simp)
      have H := regDirichletIntegral_tangent_ibp i j (b + Pi.single (j : ι) 1)
        (fun k => lt_of_le_of_lt
          (by have := Nat.cast_nonneg (α := ℝ) l.length; linarith : (2 : ℝ) ≤ l.length + 2)
          (hshift k)) hdiff hdf.continuousOn
      rw [add_sub_cancel_right] at H
      change regDirichletIntegral (b + Pi.single (j : ι) 1 - Pi.single i 1) f -
        regDirichletIntegral (b + Pi.single (j : ι) 1)
          (fun u => fderiv ℝ f u (Pi.single (j : ι) 1 - Pi.single i 1)) = _
      rw [H]
      ring
end DirichletTransform
end DirichletTransform
end
end

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory MeasureTheory.Measure Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution {N : ℕ}
    {f : (ι → ℝ) → ℂ} (hf : ContDiffNearStdSimplex ((Fintype.card ι - 1) * N) f) :
    ∃ F : (ι → ℂ) → ℂ,
      AnalyticOn ℂ F (dirichletConvergenceRegion N) ∧
        Set.EqOn F (fun b ↦ regDirichletIntegral b f) mvBetaConvergent := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
      obtain ⟨F, hF, hEq⟩ := exists_regDirichletContinuation_of_isEmpty f
      exact ⟨F, hF.mono fun _ _ => trivial, hEq⟩
  | inr _ =>
      let L := (Fintype.card ι - 1) * N
      let M := L + N
      let g := fun u => f u / powerPartitionDenom M u
      have hg : ContDiffNearStdSimplex L g := contDiffNear_div_powerPartitionDenom hf M
      have hgl (i : ι) : ContDiffNearStdSimplex (shiftList i N).length g := by
        simpa [shiftList_length, L] using hg
      let F := fun b : ι → ℂ => ∑ i, (ascPochhammer ℂ M).eval (b i) *
        shiftedDirichletIntegral i (shiftList i N) (b + Pi.single i (M : ℂ)) g
      have hF : AnalyticOnNhd ℂ F (dirichletConvergenceRegion N) := by
        intro b hb
        apply Finset.analyticAt_fun_sum
        intro i _
        have hbi : b + Pi.single i (M : ℂ) ∈ shiftRegion i (shiftList i N) := by
          constructor
          · simp only [shiftList_length, Pi.add_apply, Pi.single_eq_same, add_re, natCast_re]
            have hi := hb i
            dsimp [M, L]
            push_cast
            linarith
          · intro j
            simp only [Pi.add_apply, Pi.single_eq_of_ne j.property, add_zero, shiftList_count]
            have hj := hb j
            linarith
        have hp : AnalyticAt ℂ (fun b : ι → ℂ => (ascPochhammer ℂ M).eval (b i)) b :=
          ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (ascPochhammer ℂ M)) (b i) (mem_univ _)).comp_of_eq
            ((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).analyticAt b) rfl
        exact hp.mul (((analyticOnNhd_shiftedDirichletIntegral i (shiftList i N) (hgl i))
          _ hbi).comp_of_eq (analyticAt_id.add analyticAt_const) rfl)
      refine ⟨F, hF.analyticOn, ?_⟩
      have hFb : AnalyticOnNhd ℂ F mvBetaConvergent :=
        hF.mono (mvBetaConvergent_subset_dirichletConvergenceRegion N)
      have hnative := isOpen_mvBetaConvergent.analyticOn_iff_analyticOnNhd.mp
        (regDirichletIntegral_analyticOn hf.continuousOn)
      let b₀ : ι → ℂ := fun _ => (L + 3 : ℕ)
      have hb₀ : b₀ ∈ mvBetaConvergent := by
        intro i
        simp [b₀]
        positivity
      apply hFb.eqOn_of_preconnected_of_eventuallyEq hnative
        (by simpa using isPreconnected_dirichletConvergenceRegion (ι := ι) 0) hb₀
      have hev : ∀ᶠ b : ι → ℂ in 𝓝 b₀, ∀ i, (L : ℝ) + 2 < (b i).re := by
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
        shiftedDirichletIntegral i (shiftList i N) (b + Pi.single i (M : ℂ)) g) = _
      rw [regDirichletIntegral_power_partition hbpos hf.continuousOn M]
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      apply shiftedDirichletIntegral_eq i (shiftList i N) (hgl i)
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
