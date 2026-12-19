-- Prove2me | Definitions.hex_de.hex_72.Def_CVQKD_Parallel_Probability_GammaTails
-- name    : CVQKD_Parallel_Probability_GammaTails
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:30.300304+00:00
-- url     : https://prove2.me/theorems/de72f8a5-dd65-5a4d-8c29-440031790d31
-- title:
--   CVQKD Gaussian definitions for Parallel / Probability / GammaTails
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.Probability.GammaTails` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Exact rate-one Gamma MGF consequences, and the algebra converting them to the manuscript confidence bands. Actual component MGFs are supplied separately. Specifically, it provides `confidence_sqrt_scale`, `integrable_exp_centered`, `lower_confidence_band_iff` (3 declarations in total).
--
--   Mathematically, these definitions belong to the parallel clipping assembly, confidence bounds, reconciliation, and leftover hashing layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.Probability.GammaTails` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/Probability/GammaTails.lean#L11-L100

import Definitions.hex_f6.hex_36.Def_CVQKD_Parallel_Probability_Common
import Definitions.hex_c6.hex_70.Def_CVQKD_Parallel_Probability_ConfidenceCore

/-! Exact rate-one Gamma MGF consequences, and the algebra converting them to
the manuscript confidence bands. Actual component MGFs are supplied separately. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ProbabilityTheory
namespace CVQKD.Parallel.Probability

theorem integrable_exp_centered {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (G : Ω → ℝ) (n : ℕ) (θ : ℝ)
    (hi : Integrable (fun x => Real.exp (θ * G x)) μ) :
    Integrable (fun x => Real.exp (θ * (G x - (n : ℝ)))) μ := by
  simpa only [sub_eq_add_neg, mul_add, Real.exp_add] using
    hi.mul_const (Real.exp (θ * -(n : ℝ)))

/-- The square-root factor is unchanged when passing between norms and averages. -/
theorem confidence_sqrt_scale {n u : ℝ} (hn : 0 < n) (hu : 0 ≤ u) :
    n * Real.sqrt (2 * u / n) = Real.sqrt (2 * n * u) := by
  have hq : 0 ≤ 2 * u / n := by positivity
  have hs := Real.sq_sqrt hq
  have hsn := Real.sq_sqrt (show 0 ≤ 2 * n * u by positivity)
  have hnq : n ^ 2 * (2 * u / n) = 2 * n * u := by field_simp
  have he : (n * Real.sqrt (2 * u / n)) ^ 2 = (Real.sqrt (2 * n * u)) ^ 2 := by
    rw [mul_pow, hs, hsn, hnq]
  exact (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp he

/-- Literal equivalence between the lower confidence-band violation and its tail. -/
theorem lower_confidence_band_iff (n : ℕ) (hn : 0 < n) {u v x : ℝ}
    (hu : 0 ≤ u) (hv : 0 < v) :
    x / (n : ℝ) < kappaMinus n u * v ↔
      x / v - (n : ℝ) < -Real.sqrt (2 * (n : ℝ) * u) := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs := confidence_sqrt_scale hnR hu
  rw [div_lt_iff₀ hnR, sub_lt_iff_lt_add, div_lt_iff₀ hv]
  suffices h : kappaMinus n u * v * (n : ℝ) =
      (-Real.sqrt (2 * (n : ℝ) * u) + (n : ℝ)) * v by rw [h]
  unfold kappaMinus
  rw [← hs]
  ring

end CVQKD.Parallel.Probability


