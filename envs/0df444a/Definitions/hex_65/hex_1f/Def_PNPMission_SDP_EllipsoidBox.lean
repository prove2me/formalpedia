-- Prove2me | Definitions.hex_65.hex_1f.Def_PNPMission_SDP_EllipsoidBox
-- name    : PNPMission_SDP_EllipsoidBox
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-12-03T13:20:07.193174+00:00
-- url     : https://prove2.me/theorems/651fd23a-1f1e-5bed-abe4-a0fe5bf27c98
-- title:
--   SDP solver work: Ellipsoid Box
-- statement:
--   Part of the formalization toward `PNPMission.bhpz_sdp_solver` (solving the basic semidefinite relaxation of MAX NAE-3SAT): a module of definitions together with their proved supporting lemmas, uploaded unchanged from the mission's Lean code (`Theorems/Lemmas/EllipsoidBox.lean`).
--
--   Explicit volumes for the central-cut ellipsoid method started from a ball and run against a box,
--   over the reals.
--   * `unitBall_subset`, `volume_unitBall_le`: the unit ball lies in the cube `[-1, 1]^k`, so its
--     measure is at most `2^k`.
--   * `volume_scaled_ell_le`: the ellipsoid `ell 0 (R • 1)` has measure at most `R^k·2^k`.
--   * `box_subset_ell`: a box `closedBall b ρ` (sup norm) with `|b i| + ρ ≤ M` lies in `ell 0 (R • 1)`
--     when `k·M² ≤ R²`.
--   * `ellipsoid_iterations_box`: a sequence of central-cut steps in dimension `k ≥ 2` that starts
--     from `ell 0 (R • 1)` and whose cuts all keep the box `closedBall b ρ` has at most
--     `2(k + 1)·k·log(R/ρ)` steps.
--   This file asserts nothing about rational arithmetic, rounding or machines.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/EllipsoidBox.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

/-
Explicit volumes for the central-cut ellipsoid method started from a ball and run against a box,
over the reals.

* `unitBall_subset`, `volume_unitBall_le`: the unit ball lies in the cube `[-1, 1]^k`, so its
  measure is at most `2^k`.
* `volume_scaled_ell_le`: the ellipsoid `ell 0 (R • 1)` has measure at most `R^k·2^k`.
* `box_subset_ell`: a box `closedBall b ρ` (sup norm) with `|b i| + ρ ≤ M` lies in `ell 0 (R • 1)`
  when `k·M² ≤ R²`.
* `ellipsoid_iterations_box`: a sequence of central-cut steps in dimension `k ≥ 2` that starts
  from `ell 0 (R • 1)` and whose cuts all keep the box `closedBall b ρ` has at most
  `2(k + 1)·k·log(R/ρ)` steps.

This file asserts nothing about rational arithmetic, rounding or machines.
-/
import Definitions.hex_9f.hex_6e.Def_PNPMission_SDP_EllipsoidCount

open Matrix MeasureTheory

namespace PNPMission.Ellipsoid

theorem mem_box {k : ℕ} (b x : Fin k → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    x ∈ Metric.closedBall b ρ ↔ ∀ i, |x i - b i| ≤ ρ := by
  rw [mem_closedBall_iff_norm, pi_norm_le_iff_of_nonneg hρ]
  simp only [Pi.sub_apply, Real.norm_eq_abs]

theorem unitBall_subset (k : ℕ) : unitBall k ⊆ Metric.closedBall (0 : Fin k → ℝ) 1 := by
  intro v hv
  rw [mem_box 0 v zero_le_one]
  intro i
  have hv' : v ⬝ᵥ v ≤ 1 := hv
  have hi : v i * v i ≤ v ⬝ᵥ v :=
    Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg (v j))
      (Finset.mem_univ i)
  simp only [Pi.zero_apply, sub_zero]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem volume_unitBall_le (k : ℕ) : volume (unitBall k) ≤ ENNReal.ofReal (2 ^ k) := by
  calc volume (unitBall k) ≤ volume (Metric.closedBall (0 : Fin k → ℝ) 1) :=
        measure_mono (unitBall_subset k)
    _ = ENNReal.ofReal (2 ^ k) := by
        rw [Real.volume_pi_closedBall _ zero_le_one, Fintype.card_fin, mul_one]

theorem volume_scaled_ell_le {k : ℕ} (R : ℝ) (hR : 0 ≤ R) :
    volume (ell (0 : Fin k → ℝ) (R • (1 : Matrix (Fin k) (Fin k) ℝ))) ≤
      ENNReal.ofReal (R ^ k * 2 ^ k) := by
  rw [volume_ell, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one,
    abs_of_nonneg (pow_nonneg hR k), ENNReal.ofReal_mul (pow_nonneg hR k)]
  exact mul_le_mul_of_nonneg_left (volume_unitBall_le k) zero_le

theorem box_subset_ell {k : ℕ} (b : Fin k → ℝ) (ρ R M : ℝ) (hρ : 0 ≤ ρ) (hR : 0 < R)
    (hM : ∀ i, |b i| + ρ ≤ M) (hRM : (k : ℝ) * M ^ 2 ≤ R ^ 2) :
    Metric.closedBall b ρ ⊆ ell (0 : Fin k → ℝ) (R • (1 : Matrix (Fin k) (Fin k) ℝ)) := by
  intro x hx
  rw [mem_box b x hρ] at hx
  have hxi : ∀ i, x i * x i ≤ M ^ 2 := by
    intro i
    have h1 := abs_le.mp (hx i)
    have h2 := hM i
    have h3 := neg_abs_le (b i)
    have h4 := le_abs_self (b i)
    have hlo : -M ≤ x i := by linarith
    have hhi : x i ≤ M := by linarith
    nlinarith
  have hxx : x ⬝ᵥ x ≤ R ^ 2 := by
    have hs : x ⬝ᵥ x ≤ ∑ _i : Fin k, M ^ 2 := Finset.sum_le_sum (fun i _ => hxi i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    linarith
  have hRinv : (0 : ℝ) ≤ R⁻¹ := inv_nonneg.mpr hR.le
  have hcancel : R⁻¹ * (R⁻¹ * R ^ 2) = 1 := by
    rw [pow_two, ← mul_assoc R⁻¹ R R, inv_mul_cancel₀ hR.ne', one_mul, inv_mul_cancel₀ hR.ne']
  refine ⟨R⁻¹ • x, ?_, ?_⟩
  · show (R⁻¹ • x) ⬝ᵥ (R⁻¹ • x) ≤ 1
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    calc R⁻¹ * (R⁻¹ * (x ⬝ᵥ x)) ≤ R⁻¹ * (R⁻¹ * R ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxx hRinv) hRinv
      _ = 1 := hcancel
  · show (0 : Fin k → ℝ) + (R • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ (R⁻¹ • x) = x
    rw [zero_add, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, mul_inv_cancel₀ hR.ne',
      one_smul]

/-- A sequence of central-cut steps from `ell 0 (R • 1)` whose cuts all keep the box
`closedBall b ρ` has at most `2(k + 1)·k·log(R/ρ)` steps. -/
theorem ellipsoid_iterations_box {k : ℕ} (hk : 2 ≤ k) (c a : ℕ → Fin k → ℝ)
    (L : ℕ → Matrix (Fin k) (Fin k) ℝ)
    (hnext : ∀ n, c (n + 1) = nextCenter k (c n) (a n) (L n) ∧
      L (n + 1) = nextMatrix k (a n) (L n))
    (hg : ∀ n, a n ᵥ* L n ≠ 0) (b : Fin k → ℝ) (ρ R M : ℝ) (hρ : 0 < ρ) (hR : 0 < R)
    (hM : ∀ i, |b i| + ρ ≤ M) (hRM : (k : ℝ) * M ^ 2 ≤ R ^ 2)
    (h0 : c 0 = 0 ∧ L 0 = R • (1 : Matrix (Fin k) (Fin k) ℝ))
    (hcut : ∀ n, Metric.closedBall b ρ ⊆ {x | a n ⬝ᵥ (x - c n) ≤ 0}) (N : ℕ) :
    (N : ℝ) ≤ 2 * ((k : ℝ) + 1) * ((k : ℝ) * Real.log (R / ρ)) := by
  have hK0 : Metric.closedBall b ρ ⊆ ell (c 0) (L 0) := by
    rw [h0.1, h0.2]
    exact box_subset_ell b ρ R M hρ.le hR hM hRM
  have hK := cut_invariant hk c a L hnext hg _ hK0 hcut
  have hpow : 0 < (2 * ρ) ^ k := pow_pos (by linarith) k
  have hVK : volume (Metric.closedBall b ρ) = ENNReal.ofReal ((2 * ρ) ^ k) := by
    rw [Real.volume_pi_closedBall b hρ.le, Fintype.card_fin]
  have hV0 : volume (Metric.closedBall b ρ) ≠ 0 := by
    rw [hVK]
    exact (ENNReal.ofReal_pos.mpr hpow).ne'
  have hVtop : volume (Metric.closedBall b ρ) ≠ ⊤ := by
    rw [hVK]
    exact ENNReal.ofReal_ne_top
  have hE0 : volume (ell (c 0) (L 0)) ≤ ENNReal.ofReal (R ^ k * 2 ^ k) := by
    rw [h0.1, h0.2]
    exact volume_scaled_ell_le R hR.le
  have h0top : volume (ell (c 0) (L 0)) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE0
  have hit := ellipsoid_iterations hk c a L hnext hg _ hK hV0 hVtop h0top N
  -- bound the logarithm
  have hVr : (volume (Metric.closedBall b ρ)).toReal = (2 * ρ) ^ k := by
    rw [hVK, ENNReal.toReal_ofReal hpow.le]
  have hWle : (volume (ell (c 0) (L 0))).toReal ≤ R ^ k * 2 ^ k := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE0
    rwa [ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hR.le k) (by positivity))] at h
  have hVW : (2 * ρ) ^ k ≤ (volume (ell (c 0) (L 0))).toReal := by
    rw [← hVr]
    exact ENNReal.toReal_mono h0top (measure_mono hK0)
  have hlog : Real.log ((volume (ell (c 0) (L 0))).toReal /
      (volume (Metric.closedBall b ρ)).toReal) ≤ (k : ℝ) * Real.log (R / ρ) := by
    rw [hVr]
    have hratio : R ^ k * 2 ^ k / (2 * ρ) ^ k = (R / ρ) ^ k := by
      rw [mul_pow (2 : ℝ) ρ k, div_pow, mul_comm (R ^ k) (2 ^ k),
        mul_div_mul_left _ _ (pow_ne_zero k two_ne_zero)]
    have hle : (volume (ell (c 0) (L 0))).toReal / (2 * ρ) ^ k ≤ R ^ k * 2 ^ k / (2 * ρ) ^ k :=
      div_le_div_of_nonneg_right hWle hpow.le
    rw [hratio] at hle
    have hpos : 0 < (volume (ell (c 0) (L 0))).toReal / (2 * ρ) ^ k :=
      div_pos (lt_of_lt_of_le hpow hVW) hpow
    calc Real.log ((volume (ell (c 0) (L 0))).toReal / (2 * ρ) ^ k)
        ≤ Real.log ((R / ρ) ^ k) := Real.log_le_log hpos hle
      _ = (k : ℝ) * Real.log (R / ρ) := Real.log_pow _ _
  have hk2 : (0 : ℝ) ≤ 2 * ((k : ℝ) + 1) := by positivity
  exact hit.trans (mul_le_mul_of_nonneg_left hlog hk2)

end PNPMission.Ellipsoid


