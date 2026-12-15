-- Prove2me | solution 1 for Young.Hybrid.integrable_normSq_gaussSum_prime
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:39:11.037009+00:00
-- url     : https://prove2.me/submissions/08e1a28f-67dc-4d33-9faa-108d6021d441

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Mathlib

/-!
# A Gaussian form of Gallagher's lemma

For a finite sum `S(t) = ∑_n d_n e^{i t λ_n}` and `T > 0`,

`∫ e^{−π t²/T²} |S(t)|² dt = (T²/π) ∫ |∑_n d_n e^{−a (x − λ_n)²}|² dx`,  `a = T²/(2π)`

(`kernel_identity`). Both sides equal `T ∑_{m,n} d_m \bar d_n e^{−T²(λ_m − λ_n)²/(4π)}`. This turns
the mean square of `S` over `|t| ≤ T` into a mean square, over `x`, of sums whose coefficients
are concentrated on `|λ_n − x| ≲ 1/T`. It replaces Gallagher's lemma (which needs Plancherel
for step functions) in the proof of the hybrid large sieve.
-/

open Complex MeasureTheory Finset

namespace Young.Hybrid





/-! ### The identity -/

section identity

variable (s : Finset ℕ) (d : ℕ → ℂ) (lam : ℕ → ℝ)





theorem normSq_cast_eq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
  rw [mul_conj, normSq_eq_norm_sq]











end identity

end Young.Hybrid



open Complex MeasureTheory Finset
open Young
open Young.Hybrid
variable (s : Finset ℕ) (d : ℕ → ℂ) (lam : ℕ → ℝ)

theorem solution {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ ‖gaussSum' s d lam a x‖ ^ 2) := by
  have hb : (-(2 * a : ℂ)).re < 0 := by simp; positivity
  have hint : ∀ u v : ℝ, Integrable (fun x : ℝ ↦
      ((Real.exp (-a * (x - u) ^ 2) * Real.exp (-a * (x - v) ^ 2) : ℝ) : ℂ)) := by
    intro u v
    have h : (fun x : ℝ ↦ ((Real.exp (-a * (x - u) ^ 2) * Real.exp (-a * (x - v) ^ 2) : ℝ) : ℂ)) =
        fun x : ℝ ↦ cexp (-(2 * a : ℂ) * x ^ 2 + (2 * a * (u + v) : ℂ) * x +
          (-(a * (u ^ 2 + v ^ 2)) : ℂ)) := by
      funext x
      rw [← Real.exp_add, ofReal_exp]
      congr 1
      push_cast; ring
    rw [h]; exact integrable_cexp_quadratic' hb _ _
  have hc : Integrable (fun x : ℝ ↦ ((‖gaussSum' s d lam a x‖ ^ 2 : ℝ) : ℂ)) := by
    have h : (fun x : ℝ ↦ ((‖gaussSum' s d lam a x‖ ^ 2 : ℝ) : ℂ)) =
        fun x : ℝ ↦ ∑ m ∈ s, ∑ n ∈ s, d m * (starRingEnd ℂ) (d n) *
          ((Real.exp (-a * (x - lam m) ^ 2) * Real.exp (-a * (x - lam n) ^ 2) : ℝ) : ℂ) := by
      funext x
      rw [normSq_cast_eq, gaussSum', map_sum, sum_mul_sum]
      refine sum_congr rfl fun m _ ↦ ?_
      refine sum_congr rfl fun n _ ↦ ?_
      rw [map_mul, conj_ofReal]; push_cast; ring
    rw [h]
    exact integrable_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun n _ ↦
      (hint _ _).const_mul _
  refine (hc.norm).congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Complex.norm_real, Real.norm_eq_abs]
  exact abs_of_nonneg (by positivity)
