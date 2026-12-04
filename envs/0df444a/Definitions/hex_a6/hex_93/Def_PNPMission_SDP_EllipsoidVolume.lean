-- Prove2me | Definitions.hex_a6.hex_93.Def_PNPMission_SDP_EllipsoidVolume
-- name    : PNPMission_SDP_EllipsoidVolume
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-12-03T13:07:14.75645+00:00
-- url     : https://prove2.me/theorems/a693baa4-d3f1-59ce-a76d-66c2463f97f1
-- title:
--   SDP solver work: Ellipsoid Volume
-- statement:
--   Part of the formalization toward `PNPMission.bhpz_sdp_solver` (solving the basic semidefinite relaxation of MAX NAE-3SAT): a module of definitions together with their proved supporting lemmas, uploaded unchanged from the mission's Lean code (`Theorems/Lemmas/EllipsoidVolume.lean`).
--
--   Volume of one central-cut ellipsoid step (`EllipsoidStep.lean`).
--   `stepMap d α e` is the affine map `v ↦ A v - e/(d + 1)` with the matrix
--   `A = α·I + ((d/(d + 1) - α)·e) eᵀ` (`stepMatrix`).
--   * `det_stepMatrix`: for `e ⬝ᵥ e = 1` in dimension `k ≥ 1`, `det A = α^(k-1)·d/(d + 1)`, by the
--     matrix determinant lemma applied to `A = α·(I + (α⁻¹(d/(d + 1) - α)·e) eᵀ)`.
--   * `volume_stepMap_image`: Lebesgue measure scales by `|det A|` under `stepMap d α e`, since a
--     translation preserves it.
--   * `step_volume_ratio`: in dimension `k ≥ 2`, with `d = k` and `α = k/√(k² - 1)`, the image of any
--     set has measure at most `exp(-1/(2(k + 1)))` times the measure of the set
--     (`volume_factor_sq`).
--   This file asserts nothing about rational arithmetic, rounding or machines.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/EllipsoidVolume.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

/-
Volume of one central-cut ellipsoid step (`EllipsoidStep.lean`).

`stepMap d α e` is the affine map `v ↦ A v - e/(d + 1)` with the matrix
`A = α·I + ((d/(d + 1) - α)·e) eᵀ` (`stepMatrix`).

* `det_stepMatrix`: for `e ⬝ᵥ e = 1` in dimension `k ≥ 1`, `det A = α^(k-1)·d/(d + 1)`, by the
  matrix determinant lemma applied to `A = α·(I + (α⁻¹(d/(d + 1) - α)·e) eᵀ)`.
* `volume_stepMap_image`: Lebesgue measure scales by `|det A|` under `stepMap d α e`, since a
  translation preserves it.
* `step_volume_ratio`: in dimension `k ≥ 2`, with `d = k` and `α = k/√(k² - 1)`, the image of any
  set has measure at most `exp(-1/(2(k + 1)))` times the measure of the set
  (`volume_factor_sq`).

This file asserts nothing about rational arithmetic, rounding or machines.
-/
import Definitions.hex_ce.hex_a2.Def_PNPMission_SDP_EllipsoidStep

open Matrix MeasureTheory

namespace PNPMission.Ellipsoid

/-- The linear part of `stepMap d α e`. -/
noncomputable def stepMatrix {k : ℕ} (d α : ℝ) (e : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  α • (1 : Matrix (Fin k) (Fin k) ℝ) +
    vecMulVec ((d / (d + 1) - α) • e) e

theorem stepMatrix_mulVec {k : ℕ} (d α : ℝ) (e v : Fin k → ℝ) :
    stepMatrix d α e *ᵥ v = α • v + ((d / (d + 1) - α) * (e ⬝ᵥ v)) • e := by
  unfold stepMatrix
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_smul]
  ring

theorem det_stepMatrix {k : ℕ} (hk : 1 ≤ k) (d α : ℝ) (hα : α ≠ 0) (e : Fin k → ℝ)
    (he : e ⬝ᵥ e = 1) :
    (stepMatrix d α e).det = α ^ (k - 1) * (d / (d + 1)) := by
  have hfac : stepMatrix d α e = α • ((1 : Matrix (Fin k) (Fin k) ℝ) +
      vecMulVec (α⁻¹ • ((d / (d + 1) - α) • e)) e) := by
    have h := mul_inv_cancel₀ hα
    ext i j
    simp only [stepMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, Pi.smul_apply]
    linear_combination (-((d / (d + 1) - α) * e i * e j)) * h
  have key : α * (1 + α⁻¹ * ((d / (d + 1) - α) * 1)) = d / (d + 1) := by
    have h := mul_inv_cancel₀ hα
    linear_combination (d / (d + 1) - α) * h
  cases k with
  | zero => omega
  | succ j =>
    rw [hfac, Matrix.det_smul, Fintype.card_fin, Matrix.vecMulVec_eq (Fin 1),
      Matrix.det_one_add_replicateCol_mul_replicateRow,
      dotProduct_smul, dotProduct_smul, he]
    simp only [smul_eq_mul, Nat.add_sub_cancel]
    rw [pow_succ, mul_assoc, key]

theorem stepMap_eq {k : ℕ} (d α : ℝ) (e : Fin k → ℝ) :
    stepMap d α e =
      (fun x => x + -((1 / (d + 1)) • e)) ∘ (Matrix.toLin' (stepMatrix d α e)) := by
  funext v
  rw [Function.comp_apply, Matrix.toLin'_apply, stepMatrix_mulVec]
  unfold stepMap
  rw [sub_eq_add_neg]

/-- Lebesgue measure scales by `α^(k-1)·d/(d + 1)` (in absolute value) under one step. -/
theorem volume_stepMap_image {k : ℕ} (hk : 1 ≤ k) (d α : ℝ) (hα : α ≠ 0) (e : Fin k → ℝ)
    (he : e ⬝ᵥ e = 1) (s : Set (Fin k → ℝ)) :
    volume (stepMap d α e '' s) = ENNReal.ofReal |α ^ (k - 1) * (d / (d + 1))| * volume s := by
  rw [stepMap_eq, Set.image_comp, Set.image_add_right, measure_preimage_add_right,
    Measure.addHaar_image_linearMap, LinearMap.det_toLin', det_stepMatrix hk d α hα e he]

/-- In dimension `k ≥ 2`, one step multiplies the measure of every set by at most
`exp(-1/(2(k + 1)))`. -/
theorem step_volume_ratio (k : ℕ) (hk : 2 ≤ k) (e : Fin k → ℝ) (he : e ⬝ᵥ e = 1)
    (s : Set (Fin k → ℝ)) :
    volume (stepMap (k : ℝ) ((k : ℝ) / Real.sqrt ((k : ℝ) ^ 2 - 1)) e '' s) ≤
      ENNReal.ofReal (Real.exp (-1 / (2 * ((k : ℝ) + 1)))) * volume s := by
  have hd : (1 : ℝ) < k := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  obtain ⟨hα, hαd⟩ := alpha_spec (k : ℝ) hd
  set α := (k : ℝ) / Real.sqrt ((k : ℝ) ^ 2 - 1) with hαdef
  have hx : 0 < (k : ℝ) ^ 2 - 1 := by nlinarith
  have hα2 : α ^ 2 = (k : ℝ) ^ 2 / ((k : ℝ) ^ 2 - 1) := by
    rw [eq_div_iff hx.ne']
    exact hαd
  rw [volume_stepMap_image (by omega) (k : ℝ) α hα.ne' e he s]
  have hr0 : 0 ≤ α ^ (k - 1) * ((k : ℝ) / ((k : ℝ) + 1)) :=
    mul_nonneg (pow_nonneg hα.le _) (by positivity)
  have hsq : (α ^ (k - 1) * ((k : ℝ) / ((k : ℝ) + 1))) ^ 2 =
      (α ^ 2) ^ (k - 1) * ((k : ℝ) / ((k : ℝ) + 1)) ^ 2 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (k - 1) 2]
  have hE : Real.exp (-1 / (2 * ((k : ℝ) + 1))) ^ 2 = Real.exp (-1 / ((k : ℝ) + 1)) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (2 : ℝ) * ((k : ℝ) + 1) ≠ 0 := by positivity
    rw [← add_div, div_eq_div_iff hk2 hk1]
    ring
  have hle : α ^ (k - 1) * ((k : ℝ) / ((k : ℝ) + 1)) ≤
      Real.exp (-1 / (2 * ((k : ℝ) + 1))) := by
    rw [← pow_le_pow_iff_left₀ hr0 (Real.exp_pos _).le two_ne_zero, hsq, hE, hα2]
    exact volume_factor_sq k hk
  rw [abs_of_nonneg hr0]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hle) zero_le

end PNPMission.Ellipsoid


