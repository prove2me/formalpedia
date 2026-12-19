-- Prove2me | Definitions.hex_4a.hex_2f.Def_CVQKD_Parallel_Reconciliation_Acceptance
-- name    : CVQKD_Parallel_Reconciliation_Acceptance
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:12:59.656482+00:00
-- url     : https://prove2.me/theorems/4a2fe887-5b5b-5878-abad-3e50d5f2ea6a
-- title:
--   CVQKD Gaussian definitions for Parallel / Reconciliation / Acceptance
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.Reconciliation.Acceptance` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Deterministic certified-box geometry. This file proves the exact box containment implication from the three reconstruction/norm bounds. The literal quantised reconstruction is connected to these premises in Reconstruction.lean; no Gaussian or decoder-independence premise enters the geometry. Specifically, it provides `GramPoint`, `certifiedBox`, `correlation_error`, `correlation_im_error`, `correlation_re_error`, `empiricalGram`, `empiricalGram_mem_certifiedBox`, `empiricalGram_unitary` (8 declarations in total).
--
--   Mathematically, these definitions belong to the parallel clipping assembly, confidence bounds, reconciliation, and leftover hashing layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.Reconciliation.Acceptance` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/Reconciliation/Acceptance.lean#L15-L96

import Definitions.hex_0c.hex_aa.Def_CVQKD_Heterodyne_Covariance
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-! Deterministic certified-box geometry. This file proves the exact box
containment implication from the three reconstruction/norm bounds. The literal
quantised reconstruction is connected to these premises in Reconstruction.lean;
no Gaussian or decoder-independence premise enters the geometry. -/
noncomputable section
open scoped ComplexConjugate
open MeasureTheory
namespace CVQKD.Parallel.Reconciliation
open CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.Invariant

abbrev GramPoint := Fin 4 → ℝ

/-- The manuscript's ordered statistics `(e_A,e_B,e_R,e_I)`, with `X†Y`. -/
def empiricalGram (n : ℕ) (X Y : Outcome n) : GramPoint :=
  ![‖X‖ ^ 2 / n, ‖Y‖ ^ 2 / n, (inner ℂ X Y).re / n, (inner ℂ X Y).im / n]

/-- Inclusive certified intervals, including the exact singleton Alice norm.
`bLo,bHi` are the unnormalised sums of announced squared radii. -/
def certifiedBox (n : ℕ) (X Yhat : Outcome n) (bLo bHi D : ℝ) : Set GramPoint :=
  {e | e 0 = ‖X‖ ^ 2 / n ∧
    bLo / n ≤ e 1 ∧ e 1 ≤ bHi / n ∧
    (inner ℂ X Yhat).re / n - ‖X‖ * D / n ≤ e 2 ∧
    e 2 ≤ (inner ℂ X Yhat).re / n + ‖X‖ * D / n ∧
    (inner ℂ X Yhat).im / n - ‖X‖ * D / n ≤ e 3 ∧
    e 3 ≤ (inner ℂ X Yhat).im / n + ‖X‖ * D / n}

/-- Genuine complex correlation error; no stochastic quantisation model. -/
theorem correlation_error {n : ℕ} (X Y Yhat : Outcome n) {D : ℝ}
    (hD : ‖Y - Yhat‖ ≤ D) :
    ‖inner ℂ X (Y - Yhat)‖ ≤ ‖X‖ * D := by
  exact (norm_inner_le_norm X (Y - Yhat)).trans
    (mul_le_mul_of_nonneg_left hD (norm_nonneg X))

theorem correlation_re_error {n : ℕ} (X Y Yhat : Outcome n) {D : ℝ}
    (hD : ‖Y - Yhat‖ ≤ D) :
    |(inner ℂ X Y).re - (inner ℂ X Yhat).re| ≤ ‖X‖ * D := by
  have h := (Complex.abs_re_le_norm (inner ℂ X (Y - Yhat))).trans
    (correlation_error X Y Yhat hD)
  simpa only [inner_sub_right, Complex.sub_re] using h

theorem correlation_im_error {n : ℕ} (X Y Yhat : Outcome n) {D : ℝ}
    (hD : ‖Y - Yhat‖ ≤ D) :
    |(inner ℂ X Y).im - (inner ℂ X Yhat).im| ≤ ‖X‖ * D := by
  have h := (Complex.abs_im_le_norm (inner ℂ X (Y - Yhat))).trans
    (correlation_error X Y Yhat hD)
  simpa only [inner_sub_right, Complex.sub_im] using h

/-- Exact deterministic bridge from the reconstruction and norm bounds to
membership in Alice's entire certified box, including its endpoints. -/
theorem empiricalGram_mem_certifiedBox {n : ℕ} (hn : 0 < n)
    (X Y Yhat : Outcome n) {bLo bHi D : ℝ}
    (hLo : bLo ≤ ‖Y‖ ^ 2) (hHi : ‖Y‖ ^ 2 ≤ bHi)
    (hD : ‖Y - Yhat‖ ≤ D) :
    empiricalGram n X Y ∈ certifiedBox n X Yhat bLo bHi D := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hr := abs_le.mp (correlation_re_error X Y Yhat hD)
  have hi := abs_le.mp (correlation_im_error X Y Yhat hD)
  change _ = _ ∧ _ ≤ _ ∧ _ ≤ _ ∧ _ ≤ _ ∧ _ ≤ _ ∧ _ ≤ _ ∧ _ ≤ _
  refine ⟨rfl, div_le_div_of_nonneg_right hLo hnR.le,
    div_le_div_of_nonneg_right hHi hnR.le, ?_, ?_, ?_, ?_⟩
  · rw [← sub_div]
    apply div_le_div_of_nonneg_right _ hnR.le
    linarith [hr.1]
  · rw [← add_div]
    apply div_le_div_of_nonneg_right _ hnR.le
    linarith [hr.2]
  · rw [← sub_div]
    apply div_le_div_of_nonneg_right _ hnR.le
    linarith [hi.1]
  · rw [← add_div]
    apply div_le_div_of_nonneg_right _ hnR.le
    linarith [hi.2]

/-- The comparison event uses the same simultaneous mode unitary on X and Y. -/
theorem empiricalGram_unitary (n : ℕ) (U : ModeUnitary n) (X Y : Outcome n) :
    empiricalGram n (outcomeAction n U X) (outcomeAction n U Y) = empiricalGram n X Y := by
  simp only [empiricalGram, (outcomeAction n U).norm_map,
    (outcomeAction n U).inner_map_map]

end CVQKD.Parallel.Reconciliation


