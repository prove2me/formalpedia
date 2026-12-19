-- Prove2me | Definitions.hex_49.hex_32.Def_CVQKD_Parallel_Probability_ThermalMGF
-- name    : CVQKD_Parallel_Probability_ThermalMGF
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:31.090576+00:00
-- url     : https://prove2.me/theorems/4932b232-5ed5-56a8-8c82-49917a74c8a4
-- title:
--   CVQKD Gaussian definitions for Parallel / Probability / ThermalMGF
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.Probability.ThermalMGF` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Exact exponential sums of the occupied thermal law, including vacuum. Specifically, it provides `thermalCumulant`, `thermalCumulant_lower`, `thermalCumulant_upper`, `thermalSurprisal_centered_eq`, `thermal_centered_exponential_hasSum`, `thermal_exponential_term` (6 declarations in total).
--
--   Mathematically, these definitions belong to the parallel clipping assembly, confidence bounds, reconciliation, and leftover hashing layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.Probability.ThermalMGF` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/Probability/ThermalMGF.lean#L9-L85

import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_28.hex_6e.Def_CVQKD_Parallel_Probability_ThermalCumulant
import Definitions.hex_7f.hex_7f.Def_CVQKD_Parallel_Probability_ThermalEntropy

/-! Exact exponential sums of the occupied thermal law, including vacuum. -/
noncomputable section
namespace CVQKD.Parallel.Probability
open scoped BigOperators
open CVQKD.Components

/-- Centered cumulant of a thermal factor, with its deterministic vacuum value. -/
def thermalCumulant (r z : ℝ) : ℝ :=
  if r = 0 then 0 else geometricCumulant (-Real.log r) z

theorem thermalSurprisal_centered_eq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (k : ThermalSupport r) :
    thermalSurprisal r k - thermalEntropy r =
      (-Real.log r) * k.val - (-Real.log r) * r / (1 - r) := by
  dsimp [thermalSurprisal, thermalEntropy]
  rw [thermalWeight, Real.log_mul (sub_pos.mpr hr1).ne' (pow_pos hr0 k.val).ne',
    Real.log_pow]
  ring

theorem thermal_exponential_term {r z : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (k : ThermalSupport r) :
    thermalWeight r k.val * Real.exp (z * (thermalSurprisal r k - thermalEntropy r)) =
      ((1 - r) * Real.exp (-z * (-Real.log r) * r / (1 - r))) *
        Real.exp ((z - 1) * (-Real.log r)) ^ k.val := by
  rw [thermalSurprisal_centered_eq hr0 hr1, thermalWeight]
  have hrk : r ^ k.val = Real.exp ((k.val : ℝ) * Real.log r) := by
    rw [Real.exp_nat_mul, Real.exp_log hr0]
  rw [hrk, ← Real.exp_nat_mul]
  simp only [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Exact occupied-support exponential sum, for every tilt below one. -/
theorem thermal_centered_exponential_hasSum {r z : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hz : z < 1) :
    HasSum (fun k : ThermalSupport r => thermalWeight r k.val *
      Real.exp (z * (thermalSurprisal r k - thermalEntropy r)))
      (Real.exp (thermalCumulant r z)) := by
  rcases eq_or_lt_of_le hr0 with hr | hr
  · subst r
    simpa [thermalCumulant] using thermalWeight_support_hasSum (r := 0) (by norm_num) (by norm_num)
  · have hq : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr hr1)
    have hp0 := (Real.exp_pos ((z - 1) * (-Real.log r)))
    have hp1 : Real.exp ((z - 1) * (-Real.log r)) < 1 := by
      exact sub_pos.mp (geometric_denominator_pos hq hz)
    have hgeom := (hasSum_geometric_of_lt_one hp0.le hp1).mul_left
      ((1 - r) * Real.exp (-z * (-Real.log r) * r / (1 - r)))
    have hs : HasSum (fun k : ThermalSupport r =>
        ((1 - r) * Real.exp (-z * (-Real.log r) * r / (1 - r))) *
          Real.exp ((z - 1) * (-Real.log r)) ^ k.val)
        (((1 - r) * Real.exp (-z * (-Real.log r) * r / (1 - r))) *
          (1 - Real.exp ((z - 1) * (-Real.log r)))⁻¹) := by
      apply (hasSum_subtype_iff_of_support_subset ?_).mpr hgeom
      intro k hk
      exact mul_pos (sub_pos.mpr hr1) (pow_pos hr k)
    convert! hs using 1
    · ext k
      exact thermal_exponential_term hr hr1 k
    · rw [thermalCumulant, if_neg hr.ne']
      dsimp [geometricCumulant]
      simp only [neg_neg, Real.exp_log hr]
      rw [Real.exp_sub, Real.exp_add, Real.exp_log (sub_pos.mpr hr1),
        Real.exp_log (sub_pos.mpr hp1)]
      ring

theorem thermalCumulant_upper {r z : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hz0 : 0 ≤ z) (hz1 : z < 1) :
    thermalCumulant r z ≤ z ^ 2 / (2 * (1 - z)) := by
  rcases eq_or_lt_of_le hr0 with hr | hr
  · subst r
    simp only [thermalCumulant]
    positivity
  · simp only [thermalCumulant, if_neg hr.ne']
    exact geometricCumulant_upper (neg_pos.mpr (Real.log_neg hr hr1)) hz0 hz1

theorem thermalCumulant_lower {r z : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hz : z ≤ 0) :
    thermalCumulant r z ≤ z ^ 2 / 2 := by
  rcases eq_or_lt_of_le hr0 with hr | hr
  · subst r
    simp only [thermalCumulant]
    positivity
  · simp only [thermalCumulant, if_neg hr.ne']
    exact geometricCumulant_lower (neg_pos.mpr (Real.log_neg hr hr1)) hz

end CVQKD.Parallel.Probability


