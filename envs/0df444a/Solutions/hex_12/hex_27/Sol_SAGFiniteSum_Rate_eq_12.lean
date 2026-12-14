-- Prove2me | solution 1 for SAGFiniteSum.Rate.eq_12
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:05:30.204294+00:00
-- url     : https://prove2.me/submissions/ad981234-d7c4-4be0-8ddd-88077419fbe7

import Mathlib
import Definitions.hex_5b.hex_d7.Def_SAGFiniteSum_Rate_Model

open scoped RealInnerProductSpace

theorem solution {p n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (f' : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hgrad : ∀ i x, HasGradientAt (f i) (f' i x) x) (μ : ℝ) (hμ : 0 ≤ μ)
    (hsc : ConvexOn ℝ Set.univ (fun x => SAGA.Convex.fAvg f x - μ / 2 * ‖x‖ ^ 2))
    (d : ℝ) (x : EuclideanSpace ℝ (Fin p)) (y : Fin n → EuclideanSpace ℝ (Fin p)) :
    2 * SAGA.Convex.fAvg f x + 2 * d * ⟪SAGA.Convex.gradAvg f' x, ∑ i, y i⟫
        + μ * d ^ 2 * ‖∑ i, y i‖ ^ 2
      ≤ 2 * SAGA.Convex.fAvg f (x + d • ∑ i, y i) := by
  -- Convexity of the shifted objective suffices regardless of the sign of μ.
  clear hμ
  let v := d • ∑ i, y i
  let ℓ := fun t : ℝ => t • v + x
  have hℓ : HasDerivAt ℓ v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).add_const x
  have hi (i : Fin n) : HasDerivAt (fun t => f i (ℓ t)) ⟪f' i x, v⟫ 0 :=
    (hgrad i x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hℓ (by simp [ℓ])
  have havg : HasDerivAt (fun t => SAGA.Convex.fAvg f (ℓ t))
      ⟪SAGA.Convex.gradAvg f' x, v⟫ 0 := by
    rw [SAGA.Convex.gradAvg, real_inner_smul_left, sum_inner]
    exact (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hi i).const_mul (1 / (n : ℝ))
  have hc : ConvexOn ℝ Set.univ
      (fun t => SAGA.Convex.fAvg f (ℓ t) - μ / 2 * ‖ℓ t‖ ^ 2) := by
    simpa only [Set.preimage_univ, Function.comp_def, AffineMap.lineMap_apply_module',
      add_sub_cancel_left, ℓ] using hsc.comp_affineMap (AffineMap.lineMap x (x + v))
  have h := hc.le_slope_of_hasDerivAt (Set.mem_univ _) (Set.mem_univ _) zero_lt_one
    (havg.sub (hℓ.norm_sq.const_mul (μ / 2)))
  simp only [slope_def_field, sub_zero, div_one, ℓ, zero_smul, zero_add, one_smul,
    add_comm v x] at h
  rw [norm_add_sq_real] at h
  simp only [v, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h
  linear_combination 2 * h
