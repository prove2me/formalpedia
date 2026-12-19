-- Prove2me | Definitions.hex_96.hex_02.Def_CVQKD_Parallel_Reconciliation_Quantization_GaussExt
-- name    : CVQKD_Parallel_Reconciliation_Quantization_GaussExt
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:12:59.872986+00:00
-- url     : https://prove2.me/theorems/9602ad4f-bf3e-531b-9bfb-4077baa267ef
-- title:
--   CVQKD Gaussian definitions for Parallel / Reconciliation / Quantization (Gaussian extension)
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.Reconciliation.Quantization` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. It extends the already-published shared definition bundle `Definitions.Def_CVQKD_Parallel_Reconciliation_Quantization` with the additional declarations required specifically by the Gaussian-modulation proof. Literal finite-precision scalar quantisers of v0.5, Section 8. Radial clipping precedes the floor; coefficient floors are signed integer floors. The range proofs concern every admissible scalar input, without an acceptance assumption. Bounds with no radial clipping are stated separately. Specifically, it provides `clipped_lt_radial_add`, `coefficient`, `coefficient_error`, `coefficient_le`, `lt_coefficient_add`, `radial`, `radial_error`, `radial_le`, `radial_le_clipped`, `radial_nonneg`, and 1 further auxiliary declarations (11 declarations in total).
--
--   Mathematically, these definitions belong to the parallel clipping assembly, confidence bounds, reconciliation, and leftover hashing layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.Reconciliation.Quantization` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/Reconciliation/Quantization.lean#L31-L162

import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization

/-! Literal finite-precision scalar quantisers of v0.5, Section 8.
Radial clipping precedes the floor; coefficient floors are signed integer floors.
The range proofs concern every admissible scalar input, without an acceptance
assumption. Bounds with no radial clipping are stated separately. -/
noncomputable section
open MeasureTheory
namespace CVQKD.Parallel.Reconciliation

namespace Quantization

def radial (q : Quantization) (r : ℝ) : ℝ :=
  q.deltaR * (q.radialIndex r : ℝ)

def coefficient (q : Quantization) (a : ℝ) : ℝ :=
  q.deltaAlpha * (q.coefficientIndex a : ℝ)

theorem radial_nonneg (q : Quantization) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ q.radial r := by
  exact mul_nonneg q.deltaR_pos.le (by exact_mod_cast q.radialIndex_nonneg hr)

theorem radial_le_clipped (q : Quantization) (r : ℝ) :
    q.radial r ≤ min r q.radiusMax := by
  have h := (Int.floor_le (min r q.radiusMax / q.deltaR))
  have hh := (mul_le_mul_of_nonneg_left h q.deltaR_pos.le)
  change q.deltaR * (⌊min r q.radiusMax / q.deltaR⌋ : ℝ) ≤ min r q.radiusMax
  simpa only [mul_div_cancel₀ _ q.deltaR_pos.ne'] using hh

theorem radial_le (q : Quantization) (r : ℝ) : q.radial r ≤ r :=
  (q.radial_le_clipped r).trans (min_le_left _ _)

/-- The strict one-cell error applies to the clipped radius on all inputs. -/
theorem clipped_lt_radial_add (q : Quantization) (r : ℝ) :
    min r q.radiusMax < q.radial r + q.deltaR := by
  have h := Int.lt_floor_add_one (min r q.radiusMax / q.deltaR)
  have hh := mul_lt_mul_of_pos_left h q.deltaR_pos
  change min r q.radiusMax < q.deltaR * (⌊min r q.radiusMax / q.deltaR⌋ : ℝ) + q.deltaR
  simpa only [mul_div_cancel₀ _ q.deltaR_pos.ne', mul_add, mul_one] using hh

theorem radial_error (q : Quantization) {r : ℝ} (hr : r ≤ q.radiusMax) :
    0 ≤ r - q.radial r ∧ r - q.radial r < q.deltaR := by
  have h := q.clipped_lt_radial_add r
  rw [min_eq_left hr] at h
  exact ⟨sub_nonneg.mpr (q.radial_le r), by linarith⟩

theorem coefficient_le (q : Quantization) (a : ℝ) : q.coefficient a ≤ a := by
  have h := mul_le_mul_of_nonneg_left (Int.floor_le (a / q.deltaAlpha)) q.deltaAlpha_pos.le
  change q.deltaAlpha * (⌊a / q.deltaAlpha⌋ : ℝ) ≤ a
  simpa only [mul_div_cancel₀ _ q.deltaAlpha_pos.ne'] using h

theorem lt_coefficient_add (q : Quantization) (a : ℝ) :
    a < q.coefficient a + q.deltaAlpha := by
  have h := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (a / q.deltaAlpha)) q.deltaAlpha_pos
  change a < q.deltaAlpha * (⌊a / q.deltaAlpha⌋ : ℝ) + q.deltaAlpha
  simpa only [mul_div_cancel₀ _ q.deltaAlpha_pos.ne', mul_add, mul_one] using h

/-- Signed floors always round downward, including for negative coefficients. -/
theorem coefficient_error (q : Quantization) (a : ℝ) :
    0 ≤ a - q.coefficient a ∧ a - q.coefficient a < q.deltaAlpha := by
  exact ⟨sub_nonneg.mpr (q.coefficient_le a), by linarith [q.lt_coefficient_add a]⟩

/-- The radius interval contains the true squared radius whenever no clipping occurs. -/
theorem radial_sq_interval (q : Quantization) {r : ℝ} (hr : 0 ≤ r)
    (hclip : r ≤ q.radiusMax) :
    (q.radial r) ^ 2 ≤ r ^ 2 ∧ r ^ 2 ≤ (q.radial r + q.deltaR) ^ 2 := by
  have hq := q.radial_nonneg hr
  have hle := q.radial_le r
  have herr := q.radial_error hclip
  constructor <;> nlinarith [q.deltaR_pos]

end Quantization
end CVQKD.Parallel.Reconciliation


