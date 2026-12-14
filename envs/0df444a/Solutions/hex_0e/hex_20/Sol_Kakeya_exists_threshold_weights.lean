-- Prove2me | solution 1 for Kakeya.exists_threshold_weights
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T13:50:41.616189+00:00
-- url     : https://prove2.me/submissions/5d270d35-3184-42a6-8cb9-e7886e3cb0ff

/-
Kakeya/Cover.lean

The multi-scale covering argument (the Córdoba route to the planar Kakeya theorem).

The main results of this file are

* `volume_biUnion_closedBall_image_le` and `volume_cthickening_image_le` — a subset of a segment of
  `1`-dimensional length `λ` has an `r`-neighbourhood of area at least `2 r λ`; this converts the
  one-dimensional covering of a Kakeya segment into a lower bound for the area of its intersection
  with a tube;
* `cover_setup` — the scale decomposition of an arbitrary small-diameter countable cover, the
  disjoint refinement into threshold layers `Hs k`, and the one-dimensional coverage inequality
  `3/4 ≤ ∑ k, lam k θ`;
* `cover_sum_bound_core` — the multi-scale counting bound, assembling the discrete operator bound
  of `Kakeya.Operator` with the direction-circle pigeonhole;
* `cover_sum_bound` — the resulting statement consumed by `Kakeya.Hausdorff`: for every `d < 2`
  there is `c ≠ 0` with `∑ₙ (ediam (t n)) ^ d ≥ c` for *every* countable cover `t` of a Kakeya set
  by sets of diameter at most `1/16`.

The final assembly into `dimH E = 2` is in `Kakeya.Main`.
-/

import Mathlib

open scoped MeasureTheory ENNReal NNReal Topology BigOperators
open MeasureTheory Set Topology Metric Finset

namespace Kakeya

/-! ### Elementary sup-norm computations in `Fin 2 → ℝ` -/



end Kakeya


open scoped MeasureTheory ENNReal NNReal Topology BigOperators
open MeasureTheory Set Topology Metric Finset

open Kakeya

/-! ### Elementary sup-norm computations in `Fin 2 → ℝ` -/


lemma solution (d : ℝ) (hd : d < 2) :
    ∃ (δ ρ : ℝ) (c : ℕ → ℝ), 0 < δ ∧ 0 < ρ ∧ ρ < 1 ∧
      (∀ k : ℕ, c k = δ * ρ ^ k * k) ∧
      (∑' k : ℕ, ENNReal.ofReal (c k)) ≤ 1 / 4 ∧
      (∀ k : ℕ, 1 ≤ k → c k ^ 2 * (2 : ℝ) ^ ((k : ℝ) * (2 - d)) / k = δ ^ 2 * k) := by
  have h2d : (0 : ℝ) < 2 - d := by linarith
  set ρ : ℝ := (2 : ℝ) ^ (-(2 - d) / 2) with hρdef
  have hρpos : 0 < ρ := Real.rpow_pos_of_pos (by norm_num) _
  have hρlt : ρ < 1 := by
    rw [hρdef, show -(2 - d) / 2 = -((2 - d) / 2) by ring,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [inv_lt_one_iff₀]
    exact Or.inr (Real.one_lt_rpow (by norm_num) (by linarith))
  set S : ℝ := ρ / (1 - ρ) ^ 2 with hSdef
  have h1ρ : 0 < 1 - ρ := by linarith
  have hSnn : 0 ≤ S := by rw [hSdef]; positivity
  set δ : ℝ := 1 / (4 * (S + 1)) with hδdef
  have hδpos : 0 < δ := by rw [hδdef]; positivity
  refine ⟨δ, ρ, fun k => δ * ρ ^ k * k, hδpos, hρpos, hρlt, fun k => rfl, ?_, ?_⟩
  · have hρnorm : ‖ρ‖ < 1 := by rw [Real.norm_eq_abs, abs_lt]; exact ⟨by linarith, hρlt⟩
    have hsummable : Summable (fun k : ℕ => δ * ρ ^ k * k) := by
      have h := (hasSum_coe_mul_geometric_of_norm_lt_one hρnorm).summable
      have h2 : Summable (fun k : ℕ => δ * ((k : ℝ) * ρ ^ k)) := h.mul_left δ
      refine h2.congr fun k => ?_
      ring
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsummable]
    rw [show (1 : ℝ≥0∞) / 4 = ENNReal.ofReal (1 / 4) by
      rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp,
        show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp,
        ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]]
    apply ENNReal.ofReal_le_ofReal
    have hval : ∑' k : ℕ, δ * ρ ^ k * k = δ * S := by
      rw [show (fun k : ℕ => δ * ρ ^ k * k) = (fun k : ℕ => δ * ((k : ℝ) * ρ ^ k)) by
        funext k; ring]
      rw [tsum_mul_left, tsum_coe_mul_geometric_of_norm_lt_one hρnorm, hSdef]
    rw [hval, hδdef]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (S + 1))]
    nlinarith [hSnn]
  · intro k hk
    have hρ2 : ρ ^ 2 * (2 : ℝ) ^ (2 - d) = 1 := by
      rw [hρdef, sq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      rw [show -(2 - d) / 2 + -(2 - d) / 2 + (2 - d) = 0 by ring, Real.rpow_zero]
    have hkey : ρ ^ (2 * k) * (2 : ℝ) ^ ((k : ℝ) * (2 - d)) = 1 := by
      have h1 : (2:ℝ) ^ ((k:ℝ) * (2 - d)) = (2 ^ (2 - d)) ^ (k : ℕ) := by
        rw [mul_comm, Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
      rw [h1, pow_mul, ← mul_pow, hρ2, one_pow]
    show (δ * ρ ^ k * (k : ℝ)) ^ 2 * (2 : ℝ) ^ ((k : ℝ) * (2 - d)) / (k : ℝ) = δ ^ 2 * (k : ℝ)
    calc (δ * ρ ^ k * (k : ℝ)) ^ 2 * (2 : ℝ) ^ ((k : ℝ) * (2 - d)) / (k : ℝ)
        = δ ^ 2 * (k : ℝ) * (ρ ^ (2 * k) * (2 : ℝ) ^ ((k : ℝ) * (2 - d))) := by
          field_simp; ring
      _ = δ ^ 2 * (k : ℝ) := by rw [hkey, mul_one]
