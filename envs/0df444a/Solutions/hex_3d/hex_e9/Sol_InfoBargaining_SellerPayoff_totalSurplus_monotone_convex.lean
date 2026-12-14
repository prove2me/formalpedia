-- Prove2me | solution 1 for InfoBargaining.SellerPayoff.totalSurplus_monotone_convex
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:13:55.515161+00:00
-- url     : https://prove2.me/submissions/9fa9c594-ade1-445e-bafd-8d75bf8201c9

import Mathlib
import Definitions.hex_fa.hex_76.Def_InfoBargaining_SellerPayoff_totalSurplus

open MeasureTheory InfoBargaining.SellerPayoff

private lemma convex_surplus_at_value (u m c : ℝ) :
    ConvexOn ℝ (Set.Icc 0 1) (fun t : ℝ => max (t * u + (1 - t) * m - c) 0) := by
  have h : ConvexOn ℝ (Set.Icc 0 1) (fun t : ℝ => t * u + (1 - t) * m - c) := by
    refine ⟨convex_Icc .., ?_⟩
    intro x _ y _ a b _ _ hab
    simp only [smul_eq_mul]
    apply le_of_eq
    linear_combination (c - m) * hab
  exact h.sup (convexOn_const 0 (convex_Icc ..))

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun u => u) μ) (c : ℝ) :
    MonotoneOn (fun α => totalSurplus μ α c) (Set.Icc 0 1) ∧
      ConvexOn ℝ (Set.Icc 0 1) (fun α => totalSurplus μ α c) := by
  let v (t u : ℝ) := t * u + (1 - t) * priorMean μ
  let f (t u : ℝ) := max (v t u - c) 0
  have hv (t : ℝ) : Integrable (v t) μ :=
    (hμ.const_mul t).add (integrable_const ((1 - t) * priorMean μ))
  have hf (t : ℝ) : Integrable (f t) μ :=
    ((hv t).sub (integrable_const c)).sup (integrable_const (0 : ℝ))
  have hA (t : ℝ) : totalSurplus μ t c = ∫ u, f t u ∂μ := by
    unfold totalSurplus postMeanLaw
    rw [integral_map (by fun_prop) (by fun_prop)]
  have hconv : ConvexOn ℝ (Set.Icc 0 1) (fun t => totalSurplus μ t c) := by
    refine ⟨convex_Icc .., ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul, hA]
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hf x).const_mul a) ((hf y).const_mul b)]
    refine integral_mono (hf _) (((hf x).const_mul a).add ((hf y).const_mul b)) ?_
    intro u
    exact (convex_surplus_at_value u (priorMean μ) c).2 hx hy ha hb hab
  have hmin (t : ℝ) : totalSurplus μ 0 c ≤ totalSurplus μ t c := by
    have hmean : (∫ u, v t u - c ∂μ) = priorMean μ - c := by
      rw [integral_sub (hv t) (integrable_const c)]
      unfold v
      rw [integral_add (hμ.const_mul t) (integrable_const ((1 - t) * priorMean μ)),
        integral_const_mul]
      simp [priorMean]
      ring
    have hzero : totalSurplus μ 0 c = max (priorMean μ - c) 0 := by
      simp [hA, f, v]
    rw [hzero, hA]
    refine max_le ?_ (integral_nonneg fun u => le_max_right _ _)
    rw [← hmean]
    exact integral_mono ((hv t).sub (integrable_const c)) (hf t) fun u => le_max_left _ _
  refine ⟨?_, hconv⟩
  intro x hx y hy hxy
  exact (hconv.le_max_of_mem_Icc (Set.left_mem_Icc.mpr zero_le_one) hy
    (show x ∈ Set.Icc 0 y from ⟨hx.1, hxy⟩)).trans (max_le (hmin y) le_rfl)
