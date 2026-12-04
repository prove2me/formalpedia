-- Prove2me | Definitions.hex_ce.hex_a2.Def_PNPMission_SDP_EllipsoidStep
-- name    : PNPMission_SDP_EllipsoidStep
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-12-03T13:00:58.596253+00:00
-- url     : https://prove2.me/theorems/cea2865b-2f41-5641-a7d4-14e19c3e8652
-- title:
--   SDP solver work: Ellipsoid Step
-- statement:
--   Part of the formalization toward `PNPMission.bhpz_sdp_solver` (solving the basic semidefinite relaxation of MAX NAE-3SAT): a module of definitions together with their proved supporting lemmas, uploaded unchanged from the mission's Lean code (`Theorems/Lemmas/EllipsoidStep.lean`).
--
--   The central-cut ellipsoid step over the reals, in the coordinates where the current ellipsoid is
--   the unit ball and the cut is the half-space `e ⬝ᵥ u ≤ 0` with `e ⬝ᵥ e = 1`.
--   For `d > 1` and `α > 0` with `α²·(d² - 1) = d²` (that is, `α = d/√(d² - 1)`,
--   `alpha_spec`), the next ellipsoid is the image of the unit ball under
--       `stepMap d α e v = α·v + (d/(d + 1) - α)·(e ⬝ᵥ v)·e - e/(d + 1)`,
--   which scales by `d/(d + 1)` along `e`, by `α` orthogonally to `e`, and moves the centre by
--   `-e/(d + 1)`.
--   * `halfBall_subset`: every point `u` of the unit ball with `e ⬝ᵥ u ≤ 0` is `stepMap d α e v` for
--     some `v` of the unit ball. The witness is `v = (1/α)·(u - s·e) + ((d + 1)s + 1)/d·e` with
--     `s = e ⬝ᵥ u`, and `d²·(v ⬝ᵥ v - 1) ≤ 2(d + 1)·s·(s + 1) ≤ 0`.
--   * `volume_factor_sq`: in dimension `n ≥ 2`, with `d = n`, the squared volume ratio
--     `(α²)^(n-1)·(d/(d + 1))²` is at most `exp(-1/(n + 1))`, by `1 + x ≤ exp x` applied to both
--     factors.
--   This file asserts nothing about rational arithmetic, rounding or machines.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/EllipsoidStep.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

/-
The central-cut ellipsoid step over the reals, in the coordinates where the current ellipsoid is
the unit ball and the cut is the half-space `e ⬝ᵥ u ≤ 0` with `e ⬝ᵥ e = 1`.

For `d > 1` and `α > 0` with `α²·(d² - 1) = d²` (that is, `α = d/√(d² - 1)`,
`alpha_spec`), the next ellipsoid is the image of the unit ball under

    `stepMap d α e v = α·v + (d/(d + 1) - α)·(e ⬝ᵥ v)·e - e/(d + 1)`,

which scales by `d/(d + 1)` along `e`, by `α` orthogonally to `e`, and moves the centre by
`-e/(d + 1)`.

* `halfBall_subset`: every point `u` of the unit ball with `e ⬝ᵥ u ≤ 0` is `stepMap d α e v` for
  some `v` of the unit ball. The witness is `v = (1/α)·(u - s·e) + ((d + 1)s + 1)/d·e` with
  `s = e ⬝ᵥ u`, and `d²·(v ⬝ᵥ v - 1) ≤ 2(d + 1)·s·(s + 1) ≤ 0`.
* `volume_factor_sq`: in dimension `n ≥ 2`, with `d = n`, the squared volume ratio
  `(α²)^(n-1)·(d/(d + 1))²` is at most `exp(-1/(n + 1))`, by `1 + x ≤ exp x` applied to both
  factors.

This file asserts nothing about rational arithmetic, rounding or machines.
-/
import Mathlib

open Matrix

namespace PNPMission.Ellipsoid

/-- The affine map whose image of the unit ball is the next ellipsoid. -/
noncomputable def stepMap {k : ℕ} (d α : ℝ) (e v : Fin k → ℝ) : Fin k → ℝ :=
  α • v + ((d / (d + 1) - α) * (e ⬝ᵥ v)) • e - (1 / (d + 1)) • e

theorem self_dot_nonneg {k : ℕ} (w : Fin k → ℝ) : 0 ≤ w ⬝ᵥ w :=
  Finset.sum_nonneg (fun i _ => mul_self_nonneg (w i))

/-- The scaling `α = d/√(d² - 1)`. -/
theorem alpha_spec (d : ℝ) (hd : 1 < d) :
    0 < d / Real.sqrt (d ^ 2 - 1) ∧ (d / Real.sqrt (d ^ 2 - 1)) ^ 2 * (d ^ 2 - 1) = d ^ 2 := by
  have hx : 0 < d ^ 2 - 1 := by nlinarith
  refine ⟨div_pos (by linarith) (Real.sqrt_pos.mpr hx), ?_⟩
  rw [div_pow, Real.sq_sqrt hx.le, div_mul_cancel₀ _ hx.ne']

/-- The half of the unit ball cut by `e ⬝ᵥ u ≤ 0` lies in the image of the unit ball under
`stepMap d α e`. -/
theorem halfBall_subset {k : ℕ} (d α : ℝ) (hd : 1 < d) (hα : 0 < α)
    (hαd : α ^ 2 * (d ^ 2 - 1) = d ^ 2)
    (e u : Fin k → ℝ) (he : e ⬝ᵥ e = 1) (hu : u ⬝ᵥ u ≤ 1) (hcut : e ⬝ᵥ u ≤ 0) :
    ∃ v : Fin k → ℝ, v ⬝ᵥ v ≤ 1 ∧ stepMap d α e v = u := by
  have hα0 : α ≠ 0 := hα.ne'
  have hd0 : d ≠ 0 := by intro h; rw [h] at hd; linarith
  have hd1 : d + 1 ≠ 0 := by intro h; linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = e ⬝ᵥ u := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin k → ℝ, w = u - s • e := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((d + 1) * s + 1) / d := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin k → ℝ, v = (1 / α) • w + c • e := ⟨_, rfl⟩
  have hew : e ⬝ᵥ w = 0 := by
    rw [hw, dotProduct_sub, dotProduct_smul, he, ← hs]
    simp
  have hww : w ⬝ᵥ w = u ⬝ᵥ u - s ^ 2 := by
    simp only [hw, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, he,
      smul_eq_mul]
    rw [dotProduct_comm u e, ← hs]
    ring
  have hev : e ⬝ᵥ v = c := by
    rw [hv, dotProduct_add, dotProduct_smul, dotProduct_smul, hew, he]
    simp
  have hvv : v ⬝ᵥ v = (1 / α) ^ 2 * (w ⬝ᵥ w) + c ^ 2 := by
    simp only [hv, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, he,
      smul_eq_mul]
    rw [dotProduct_comm w e, hew]
    ring
  refine ⟨v, ?_, ?_⟩
  · -- the witness lies in the unit ball
    have hsq : s ^ 2 ≤ 1 := by
      have h := self_dot_nonneg w
      rw [hww] at h
      linarith
    have hs1 : -1 ≤ s := by nlinarith
    have hs0 : s ≤ 0 := by rw [hs]; exact hcut
    have ka : (1 / α) ^ 2 * d ^ 2 = d ^ 2 - 1 := by
      have h : (1 / α) ^ 2 * (α ^ 2 * (d ^ 2 - 1)) = d ^ 2 - 1 := by
        rw [← mul_assoc, ← mul_pow, one_div_mul_cancel hα0, one_pow, one_mul]
      rwa [hαd] at h
    have hcd : c ^ 2 * d ^ 2 = ((d + 1) * s + 1) ^ 2 := by
      rw [hc, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hd0)]
    have hd2 : 0 < d ^ 2 := by positivity
    have key : ((1 / α) ^ 2 * (u ⬝ᵥ u - s ^ 2) + c ^ 2) * d ^ 2 ≤ 1 * d ^ 2 := by
      have e1 : ((1 / α) ^ 2 * (u ⬝ᵥ u - s ^ 2) + c ^ 2) * d ^ 2 =
          (d ^ 2 - 1) * (u ⬝ᵥ u - s ^ 2) + ((d + 1) * s + 1) ^ 2 := by
        rw [← hcd, ← ka]
        ring
      rw [e1]
      have hd21 : 0 ≤ d ^ 2 - 1 := by nlinarith
      have h3 : (d ^ 2 - 1) * (u ⬝ᵥ u - s ^ 2) ≤ (d ^ 2 - 1) * (1 - s ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hd21
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ d + 1)
        (mul_nonneg (by linarith : (0 : ℝ) ≤ -s) (by linarith : (0 : ℝ) ≤ s + 1))]
    rw [hvv, hww]
    exact le_of_mul_le_mul_right key hd2
  · -- the witness is mapped to `u`
    have k1 : α * (1 / α) = 1 := by rw [mul_one_div, div_self hα0]
    have k2 : d / (d + 1) * c = s + 1 / (d + 1) := by
      rw [hc]
      field_simp
    unfold stepMap
    rw [hev, hv, hw]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (u i - s * e i) * k1 + e i * k2

/-- The squared volume ratio of one step in dimension `n ≥ 2`. -/
theorem volume_factor_sq (n : ℕ) (hn : 2 ≤ n) :
    ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) ^ (n - 1) * ((n : ℝ) / ((n : ℝ) + 1)) ^ 2 ≤
      Real.exp (-1 / ((n : ℝ) + 1)) := by
  have hd : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 0 < (n : ℝ) ^ 2 - 1 := by nlinarith
  have hx0 : (n : ℝ) ^ 2 - 1 ≠ 0 := hx.ne'
  have hd1 : (n : ℝ) + 1 ≠ 0 := by intro h; linarith
  have e1 : (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) = 1 / ((n : ℝ) ^ 2 - 1) + 1 := by
    field_simp
    ring
  have e2 : (n : ℝ) / ((n : ℝ) + 1) = -1 / ((n : ℝ) + 1) + 1 := by
    field_simp
    ring
  have h1 : (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) ≤ Real.exp (1 / ((n : ℝ) ^ 2 - 1)) := by
    rw [e1]
    exact Real.add_one_le_exp _
  have h2 : (n : ℝ) / ((n : ℝ) + 1) ≤ Real.exp (-1 / ((n : ℝ) + 1)) := by
    rw [e2]
    exact Real.add_one_le_exp _
  have h1' := pow_le_pow_left₀ (div_nonneg (by positivity) hx.le) h1 (n - 1)
  have h2' := pow_le_pow_left₀ (by positivity) h2 2
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hcoef : ((n : ℝ) - 1) * (1 / ((n : ℝ) ^ 2 - 1)) = 1 / ((n : ℝ) + 1) := by
    field_simp
    ring
  calc ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) ^ (n - 1) * ((n : ℝ) / ((n : ℝ) + 1)) ^ 2
      ≤ Real.exp (1 / ((n : ℝ) ^ 2 - 1)) ^ (n - 1) * Real.exp (-1 / ((n : ℝ) + 1)) ^ 2 :=
        mul_le_mul h1' h2' (by positivity) (by positivity)
    _ = Real.exp (-1 / ((n : ℝ) + 1)) := by
        rw [← Real.exp_nat_mul (1 / ((n : ℝ) ^ 2 - 1)) (n - 1), pow_two (Real.exp (-1 / ((n : ℝ) + 1))), ← Real.exp_add,
          ← Real.exp_add, hcast, hcoef]
        congr 1
        ring

end PNPMission.Ellipsoid


