-- Prove2me | Definitions.hex_01.hex_0b.Def_PNPMission_SDP_EllipsoidInexact
-- name    : PNPMission_SDP_EllipsoidInexact
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-12-03T13:07:39.6691+00:00
-- url     : https://prove2.me/theorems/010b4b67-c243-5fa6-bb83-658426f2b620
-- title:
--   SDP solver work: Ellipsoid Inexact
-- statement:
--   Part of the formalization toward `PNPMission.bhpz_sdp_solver` (solving the basic semidefinite relaxation of MAX NAE-3SAT): a module of definitions together with their proved supporting lemmas, uploaded unchanged from the mission's Lean code (`Theorems/Lemmas/EllipsoidInexact.lean`).
--
--   An inexact central-cut step, in the coordinates where the current ellipsoid is the unit ball and
--   the cut is `e ⬝ᵥ u ≤ 0` with `e ⬝ᵥ e = 1`.
--   The exact step (`EllipsoidStep.lean`) uses `α = d/√(d² - 1)` and moves the centre by
--   `-e/(d + 1)`. Here `α` only satisfies `d² ≤ α²(d² - 1)`, the centre moves by `-θ·e/(d + 1)` with
--   `0 ≤ θ ≤ 1`, and the whole map is enlarged by a factor `γ > 0` with
--   `d² + 2(d + 1)(1 - θ) ≤ γ²d²`:
--       `stepMapI d α γ θ e v = γ·(α·v + (d/(d + 1) - α)(e ⬝ᵥ v)·e) - θ/(d + 1)·e`.
--   * `halfBall_subset_inexact`: every point `u` of the unit ball with `e ⬝ᵥ u ≤ 0` is
--     `stepMapI d α γ θ e v` for some `v` of the unit ball. With `s = e ⬝ᵥ u` and
--     `c = ((d + 1)s + θ)/d`, the witness is `v = γ⁻¹·((1/α)(u - s·e) + c·e)`, and
--     `d²·|γ v|² ≤ d² + 2(d + 1)s(s + θ) + θ² - 1 ≤ d² + 2(d + 1)(1 - θ)`.
--   * `volume_factor_inexact`: in dimension `k ≥ 2`, with `d = k`, if
--     `α²(k² - 1) ≤ k²(1 + μ)`, `γ² ≤ 1 + μ` and `0 ≤ μ ≤ 1/(8k²)`, then the squared volume factor
--     `(γ^k·α^(k-1)·k/(k + 1))²` is at most `exp(-1/(2(k + 1)))`.
--   With rational `α`, `γ` and `θ` these parameters can be chosen without square roots. This file
--   asserts nothing about rounding the matrix entries or about machines.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/EllipsoidInexact.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

/-
An inexact central-cut step, in the coordinates where the current ellipsoid is the unit ball and
the cut is `e ⬝ᵥ u ≤ 0` with `e ⬝ᵥ e = 1`.

The exact step (`EllipsoidStep.lean`) uses `α = d/√(d² - 1)` and moves the centre by
`-e/(d + 1)`. Here `α` only satisfies `d² ≤ α²(d² - 1)`, the centre moves by `-θ·e/(d + 1)` with
`0 ≤ θ ≤ 1`, and the whole map is enlarged by a factor `γ > 0` with
`d² + 2(d + 1)(1 - θ) ≤ γ²d²`:

    `stepMapI d α γ θ e v = γ·(α·v + (d/(d + 1) - α)(e ⬝ᵥ v)·e) - θ/(d + 1)·e`.

* `halfBall_subset_inexact`: every point `u` of the unit ball with `e ⬝ᵥ u ≤ 0` is
  `stepMapI d α γ θ e v` for some `v` of the unit ball. With `s = e ⬝ᵥ u` and
  `c = ((d + 1)s + θ)/d`, the witness is `v = γ⁻¹·((1/α)(u - s·e) + c·e)`, and
  `d²·|γ v|² ≤ d² + 2(d + 1)s(s + θ) + θ² - 1 ≤ d² + 2(d + 1)(1 - θ)`.
* `volume_factor_inexact`: in dimension `k ≥ 2`, with `d = k`, if
  `α²(k² - 1) ≤ k²(1 + μ)`, `γ² ≤ 1 + μ` and `0 ≤ μ ≤ 1/(8k²)`, then the squared volume factor
  `(γ^k·α^(k-1)·k/(k + 1))²` is at most `exp(-1/(2(k + 1)))`.

With rational `α`, `γ` and `θ` these parameters can be chosen without square roots. This file
asserts nothing about rounding the matrix entries or about machines.
-/
import Definitions.hex_ce.hex_a2.Def_PNPMission_SDP_EllipsoidStep

open Matrix

namespace PNPMission.Ellipsoid

/-- The inexact step map. -/
noncomputable def stepMapI {k : ℕ} (d α γ θ : ℝ) (e v : Fin k → ℝ) : Fin k → ℝ :=
  γ • (α • v + ((d / (d + 1) - α) * (e ⬝ᵥ v)) • e) - (θ / (d + 1)) • e

theorem halfBall_subset_inexact {k : ℕ} (d α γ θ : ℝ) (hd : 1 < d) (hα : 0 < α)
    (hαd : d ^ 2 ≤ α ^ 2 * (d ^ 2 - 1)) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hγ : 0 < γ)
    (hγd : d ^ 2 + 2 * (d + 1) * (1 - θ) ≤ γ ^ 2 * d ^ 2)
    (e u : Fin k → ℝ) (he : e ⬝ᵥ e = 1) (hu : u ⬝ᵥ u ≤ 1) (hcut : e ⬝ᵥ u ≤ 0) :
    ∃ v : Fin k → ℝ, v ⬝ᵥ v ≤ 1 ∧ stepMapI d α γ θ e v = u := by
  have hα0 : α ≠ 0 := hα.ne'
  have hγ0 : γ ≠ 0 := hγ.ne'
  have hd0 : d ≠ 0 := by intro h; rw [h] at hd; linarith
  have hd1 : d + 1 ≠ 0 := by intro h; linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = e ⬝ᵥ u := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin k → ℝ, w = u - s • e := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((d + 1) * s + θ) / d := ⟨_, rfl⟩
  obtain ⟨v0, hv0⟩ : ∃ v0 : Fin k → ℝ, v0 = (1 / α) • w + c • e := ⟨_, rfl⟩
  have hew : e ⬝ᵥ w = 0 := by
    rw [hw, dotProduct_sub, dotProduct_smul, he, ← hs]
    simp
  have hww : w ⬝ᵥ w = u ⬝ᵥ u - s ^ 2 := by
    simp only [hw, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, he,
      smul_eq_mul]
    rw [dotProduct_comm u e, ← hs]
    ring
  have hev0 : e ⬝ᵥ v0 = c := by
    rw [hv0, dotProduct_add, dotProduct_smul, dotProduct_smul, hew, he]
    simp
  have hvv0 : v0 ⬝ᵥ v0 = (1 / α) ^ 2 * (w ⬝ᵥ w) + c ^ 2 := by
    simp only [hv0, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, he,
      smul_eq_mul]
    rw [dotProduct_comm w e, hew]
    ring
  refine ⟨γ⁻¹ • v0, ?_, ?_⟩
  · -- the witness lies in the unit ball
    have hw0 : 0 ≤ u ⬝ᵥ u - s ^ 2 := by
      rw [← hww]
      exact self_dot_nonneg w
    have hs0 : s ≤ 0 := by rw [hs]; exact hcut
    have hs1 : -1 ≤ s := by nlinarith
    have hd21 : 0 ≤ d ^ 2 - 1 := by nlinarith
    have ka : (1 / α) ^ 2 * d ^ 2 ≤ d ^ 2 - 1 := by
      have h : (1 / α) ^ 2 * (α ^ 2 * (d ^ 2 - 1)) = d ^ 2 - 1 := by
        rw [← mul_assoc, ← mul_pow, one_div_mul_cancel hα0, one_pow, one_mul]
      calc (1 / α) ^ 2 * d ^ 2 ≤ (1 / α) ^ 2 * (α ^ 2 * (d ^ 2 - 1)) :=
            mul_le_mul_of_nonneg_left hαd (sq_nonneg _)
        _ = d ^ 2 - 1 := h
    have hcd : c ^ 2 * d ^ 2 = ((d + 1) * s + θ) ^ 2 := by
      rw [hc, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hd0)]
    have e1 : v0 ⬝ᵥ v0 * d ^ 2 =
        (1 / α) ^ 2 * d ^ 2 * (u ⬝ᵥ u - s ^ 2) + ((d + 1) * s + θ) ^ 2 := by
      rw [hvv0, hww, ← hcd]
      ring
    have h2 : (1 / α) ^ 2 * d ^ 2 * (u ⬝ᵥ u - s ^ 2) ≤ (d ^ 2 - 1) * (u ⬝ᵥ u - s ^ 2) :=
      mul_le_mul_of_nonneg_right ka hw0
    have h3 : (d ^ 2 - 1) * (u ⬝ᵥ u - s ^ 2) ≤ (d ^ 2 - 1) * (1 - s ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hd21
    have h4 : (d ^ 2 - 1) * (1 - s ^ 2) + ((d + 1) * s + θ) ^ 2 ≤
        d ^ 2 + 2 * (d + 1) * (1 - θ) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ d + 1)
          (mul_nonneg (by linarith : (0 : ℝ) ≤ s + 1) (by linarith : (0 : ℝ) ≤ 1 - θ - s)),
        mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - θ) (by linarith : (0 : ℝ) ≤ 1 + θ)]
    have hd2 : 0 < d ^ 2 := by positivity
    have key : v0 ⬝ᵥ v0 * d ^ 2 ≤ γ ^ 2 * d ^ 2 := by linarith
    have hv0le : v0 ⬝ᵥ v0 ≤ γ ^ 2 := le_of_mul_le_mul_right key hd2
    have hγinv : (0 : ℝ) ≤ γ⁻¹ := inv_nonneg.mpr hγ.le
    have hcancel : γ⁻¹ * (γ⁻¹ * γ ^ 2) = 1 := by
      rw [pow_two, ← mul_assoc γ⁻¹ γ γ, inv_mul_cancel₀ hγ0, one_mul, inv_mul_cancel₀ hγ0]
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    calc γ⁻¹ * (γ⁻¹ * (v0 ⬝ᵥ v0)) ≤ γ⁻¹ * (γ⁻¹ * γ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv0le hγinv) hγinv
      _ = 1 := hcancel
  · -- the witness is mapped to `u`
    have kA : α * (1 / α) = 1 := by rw [mul_one_div, div_self hα0]
    have kG : γ * γ⁻¹ = 1 := mul_inv_cancel₀ hγ0
    have k2 : d / (d + 1) * c = s + θ / (d + 1) := by
      rw [hc]
      field_simp
    have hev : e ⬝ᵥ γ⁻¹ • v0 = γ⁻¹ * c := by
      rw [dotProduct_smul, hev0, smul_eq_mul]
    unfold stepMapI
    rw [hev, hv0, hw]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (γ * γ⁻¹ * (u i - s * e i)) * kA +
      ((u i - s * e i) + d / (d + 1) * c * e i) * kG + e i * k2

/-- The squared volume factor of an inexact step in dimension `k ≥ 2`. -/
theorem volume_factor_inexact (k : ℕ) (hk : 2 ≤ k) (α γ μ : ℝ) (hμ : 0 ≤ μ)
    (hμk : μ * (8 * (k : ℝ) ^ 2) ≤ 1)
    (hαu : α ^ 2 * ((k : ℝ) ^ 2 - 1) ≤ (k : ℝ) ^ 2 * (1 + μ)) (hγu : γ ^ 2 ≤ 1 + μ) :
    (γ ^ k * (α ^ (k - 1) * ((k : ℝ) / ((k : ℝ) + 1)))) ^ 2 ≤
      Real.exp (-1 / (2 * ((k : ℝ) + 1))) := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hx : 0 < (k : ℝ) ^ 2 - 1 := by nlinarith
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hD := volume_factor_sq k hk
  have hα2 : α ^ 2 ≤ (k : ℝ) ^ 2 / ((k : ℝ) ^ 2 - 1) * (1 + μ) := by
    rw [show (k : ℝ) ^ 2 / ((k : ℝ) ^ 2 - 1) * (1 + μ) =
        (k : ℝ) ^ 2 * (1 + μ) / ((k : ℝ) ^ 2 - 1) by ring, le_div_iff₀ hx]
    exact hαu
  have h1 : (α ^ 2) ^ (k - 1) ≤ ((k : ℝ) ^ 2 / ((k : ℝ) ^ 2 - 1) * (1 + μ)) ^ (k - 1) :=
    pow_le_pow_left₀ (sq_nonneg α) hα2 _
  have h2 : (γ ^ 2) ^ k ≤ (1 + μ) ^ k := pow_le_pow_left₀ (sq_nonneg γ) hγu _
  have h3 : (1 + μ) ^ (k - 1) ≤ (1 + μ) ^ k := pow_le_pow_right₀ (by linarith) (Nat.sub_le k 1)
  have h5 : (1 + μ) ^ k ≤ Real.exp ((k : ℝ) * μ) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp μ]) k
  have hq : (0 : ℝ) ≤ ((k : ℝ) / ((k : ℝ) + 1)) ^ 2 := sq_nonneg _
  have hDq : (0 : ℝ) ≤ ((k : ℝ) ^ 2 / ((k : ℝ) ^ 2 - 1)) ^ (k - 1) *
      ((k : ℝ) / ((k : ℝ) + 1)) ^ 2 :=
    mul_nonneg (pow_nonneg (div_nonneg (sq_nonneg _) hx.le) _) hq
  have hμ1 : (0 : ℝ) ≤ 1 + μ := by linarith
  have hexp : 2 * (k : ℝ) * μ ≤ 1 / (2 * ((k : ℝ) + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ (k : ℝ) - 1)
      (by linarith : (0 : ℝ) ≤ (k : ℝ))) hμ]
  have hsplit : 1 / ((k : ℝ) + 1) = 2 * (1 / (2 * ((k : ℝ) + 1))) := by
    rw [mul_one_div, ← div_div, div_self two_ne_zero]
  calc (γ ^ k * (α ^ (k - 1) * ((k : ℝ) / ((k : ℝ) + 1)))) ^ 2
      = (γ ^ 2) ^ k * ((α ^ 2) ^ (k - 1) * ((k : ℝ) / ((k : ℝ) + 1)) ^ 2) := by ring
    _ ≤ (1 + μ) ^ k *
          (((k : ℝ) ^ 2 / ((k : ℝ) ^ 2 - 1) * (1 + μ)) ^ (k - 1) *
            ((k : ℝ) / ((k : ℝ) + 1)) ^ 2) :=
        mul_le_mul h2 (mul_le_mul_of_nonneg_right h1 hq)
          (mul_nonneg (pow_nonneg (sq_nonneg α) _) hq) (pow_nonneg hμ1 k)
    _ = ((1 + μ) ^ k * (1 + μ) ^ (k - 1)) *
          (((k : ℝ) ^ 2 / ((k : ℝ) ^ 2 - 1)) ^ (k - 1) * ((k : ℝ) / ((k : ℝ) + 1)) ^ 2) := by
        rw [mul_pow]
        ring
    _ ≤ (Real.exp ((k : ℝ) * μ) * Real.exp ((k : ℝ) * μ)) * Real.exp (-1 / ((k : ℝ) + 1)) :=
        mul_le_mul (mul_le_mul h5 (h3.trans h5) (pow_nonneg hμ1 _) (Real.exp_pos _).le) hD
          hDq (by positivity)
    _ = Real.exp ((k : ℝ) * μ + (k : ℝ) * μ + -1 / ((k : ℝ) + 1)) := by
        rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (-1 / (2 * ((k : ℝ) + 1))) := by
        apply Real.exp_le_exp.mpr
        rw [neg_div, neg_div, hsplit]
        linarith

end PNPMission.Ellipsoid


