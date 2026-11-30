-- Prove2me | solution 1 for EthierKurtz.path_integral_measurable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:03:03.778141+00:00
-- url     : https://prove2.me/submissions/61c4e2b1-c41d-47a8-ac23-cb3ba0a3cd4a

import Mathlib

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace PathIntegralAux

variable {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]

/-- right grid point -/
noncomputable def gr (m : ℕ) (u : ℝ) : ℝ≥0 := (⌈u * 2 ^ m⌉₊ : ℝ≥0) / 2 ^ m

lemma gr_coe (m : ℕ) (u : ℝ) : (gr m u : ℝ) = (⌈u * 2 ^ m⌉₊ : ℝ) / 2 ^ m := by
  simp [gr]

lemma measurable_gr_index (m : ℕ) : Measurable (fun u : ℝ => ⌈u * 2 ^ m⌉₊) :=
  (measurable_id.mul_const _).nat_ceil

lemma le_gr (m : ℕ) (u : ℝ) : u.toNNReal ≤ gr m u := by
  rw [← NNReal.coe_le_coe, gr_coe, Real.coe_toNNReal']
  rcases le_or_gt u 0 with h | h
  · rw [max_eq_right h]; positivity
  · rw [max_eq_left h.le, le_div_iff₀ (by positivity)]; exact Nat.le_ceil _

lemma gr_le (m : ℕ) (u : ℝ) : (gr m u : ℝ) ≤ max u 0 + 1 / 2 ^ m := by
  rw [gr_coe, div_le_iff₀ (by positivity), add_mul, one_div, inv_mul_cancel₀ (by positivity)]
  rcases le_or_gt u 0 with h | h
  · have : ⌈u * 2 ^ m⌉₊ = 0 := Nat.ceil_eq_zero.2 (mul_nonpos_of_nonpos_of_nonneg h (by positivity))
    rw [this, max_eq_right h]; simp
  · rw [max_eq_left h.le]
    exact (Nat.ceil_lt_add_one (by positivity)).le

lemma tendsto_gr (u : ℝ) : Tendsto (fun m => gr m u) atTop (𝓝[Set.Ici u.toNNReal] u.toNNReal) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m => le_gr m u⟩
  rw [← NNReal.tendsto_coe]
  have : Tendsto (fun m : ℕ => max u 0 + 1 / 2 ^ m) atTop (𝓝 (max u 0 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)))
  rw [add_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ => ((u.toNNReal : ℝ)))
    tendsto_const_nhds ?_ (fun m => NNReal.coe_le_coe.2 (le_gr m u)) (fun m => gr_le m u)
  simpa [Real.coe_toNNReal'] using this

lemma measurable_of_rightCont {y : ℝ≥0 → F} (hy : ∀ u, ContinuousWithinAt y (Set.Ici u) u) :
    Measurable y := by
  set g : ℕ → ℝ≥0 → ℝ≥0 := fun m u => gr m (u : ℝ) with hg
  have hgm : ∀ m, Measurable (fun u => y (g m u)) := by
    intro m
    exact (measurable_from_nat (f := fun j : ℕ => y ((j : ℝ≥0) / 2 ^ m))).comp
      ((measurable_gr_index m).comp measurable_coe_nnreal_real)
  refine measurable_of_tendsto_metrizable hgm (tendsto_pi_nhds.2 fun u => ?_)
  have := tendsto_gr (u : ℝ)
  simp only [Real.toNNReal_coe] at this
  exact (hy u).tendsto.comp this

end PathIntegralAux

open PathIntegralAux

theorem solution {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (hg : Continuous g) (s t : ℝ) :
    ∃ F : (ℝ≥0 → EuclideanSpace ℝ (Fin d)) → ℝ, Measurable F ∧
      ∀ y : ℝ≥0 → EuclideanSpace ℝ (Fin d), (∀ u, ContinuousWithinAt y (Set.Ici u) u) →
        (∀ T : ℝ≥0, BddAbove ((fun u => ‖y u‖) '' Set.Iic T)) →
        F y = ∫ u in s..t, g (y u.toNNReal) := by
  set Fm : ℕ → (ℝ≥0 → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun m y => ∫ u in s..t, g (y (gr m u)) with hFm
  have hH : ∀ m, Measurable (fun p : (ℝ≥0 → EuclideanSpace ℝ (Fin d)) × ℝ =>
      g (p.1 (gr m p.2))) := by
    intro m
    have hΦ : Measurable (fun p : (ℝ≥0 → EuclideanSpace ℝ (Fin d)) × ℕ =>
        g (p.1 ((p.2 : ℝ≥0) / 2 ^ m))) :=
      measurable_from_prod_countable_left (fun k =>
        hg.measurable.comp (measurable_pi_apply ((k : ℝ≥0) / 2 ^ m)))
    exact hΦ.comp (measurable_fst.prodMk ((measurable_gr_index m).comp measurable_snd))
  have hFmm : ∀ m, Measurable (Fm m) := by
    intro m
    have h1 : ∀ (μ : Measure ℝ) [SFinite μ], Measurable
        (fun (y : ℝ≥0 → EuclideanSpace ℝ (Fin d)) => ∫ u, g (y (gr m u)) ∂μ) := by
      intro μ _
      exact (StronglyMeasurable.integral_prod_right (f := fun (y : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (u : ℝ) => g (y (gr m u)))
        (hH m).stronglyMeasurable).measurable
    simp only [hFm, intervalIntegral]
    exact (h1 _).sub (h1 _)
  refine ⟨fun y => limsup (fun m => Fm m y) atTop, Measurable.limsup hFmm, fun y hy hbd => ?_⟩
  refine Tendsto.limsup_eq ?_
  -- dominated convergence
  obtain ⟨B, hB⟩ := hbd ((max s t).toNNReal + 1)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) B).exists_bound_of_continuousOn
    hg.continuousOn
  have hbound : ∀ m, ∀ u ∈ Set.uIoc s t, ‖g (y (gr m u))‖ ≤ C := by
    intro m u hu
    apply hC
    rw [mem_closedBall_zero_iff]
    apply hB
    refine ⟨gr m u, ?_, rfl⟩
    have hu' : u ≤ max s t := by
      rcases le_total s t with h | h
      · rw [Set.uIoc_of_le h] at hu; exact le_trans hu.2 (le_max_right _ _)
      · rw [Set.uIoc_of_ge h] at hu; exact le_trans hu.2 (le_max_left _ _)
    rw [Set.mem_Iic, ← NNReal.coe_le_coe]
    have := gr_le m u
    have h2 : (1 : ℝ) / 2 ^ m ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    push_cast
    rw [Real.coe_toNNReal']
    have : max u 0 ≤ max (max s t) 0 := max_le_max hu' le_rfl
    linarith
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
    intervalIntegrable_const ?_
  · refine Eventually.of_forall fun m => ?_
    exact ((hH m).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · exact Eventually.of_forall fun m => ae_of_all _ (hbound m)
  · refine ae_of_all _ fun u _ => ?_
    exact (hg.tendsto _).comp ((hy _).tendsto.comp (tendsto_gr u))
