-- Prove2me | Definitions.hex_8a.hex_5a.Def_CVQKD_HolevoScore_NormalizedRounding
-- name    : CVQKD_HolevoScore_NormalizedRounding
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:26:29.054833+00:00
-- url     : https://prove2.me/theorems/8a5adb15-e6e4-5ac6-b253-cb2862031bbe
-- title:
--   CVQKD Gaussian definitions for HolevoScore / NormalizedRounding
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.HolevoScore.NormalizedRounding` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. The manuscript's symbolic decimal-grid rule is checked before the exact normalisation quotient is taken. No numerical estimate enters this construction. Specifically, it provides `gridRound`, `gridRound_correlation_error`, `gridRound_diagonal_margin`, `gridCeil`, `gridNearest`, `gridNearest_error`, `le_gridCeil` (7 declarations in total).
--
--   Mathematically, these definitions belong to the normalised tangent-score Holevo functionals, PSD rounding, and symbolic grid certificates layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.HolevoScore.NormalizedRounding` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/HolevoScore/NormalizedRounding.lean#L12-L46

import Definitions.hex_80.hex_3b.Def_CVQKD_HolevoScore_Geometry
import Definitions.hex_6b.hex_e6.Def_CVQKD_HolevoScore_Normalized
import Mathlib.Algebra.Order.Round

/-! The manuscript's symbolic decimal-grid rule is checked before the exact
normalisation quotient is taken. No numerical estimate enters this construction. -/
noncomputable section
open scoped ComplexOrder
namespace CVQKD.HolevoScore
open CVQKD.Parallel.Probability JointHolevoPilot

/-- Upward rounding on a positive grid. -/
def gridCeil (h x : ℝ) : ℝ := h*(⌈x/h⌉ : ℤ)

/-- Nearest rounding, with the tie convention of `Int.round`. -/
def gridNearest (h x : ℝ) : ℝ := h*(round (x/h) : ℤ)

theorem le_gridCeil {h : ℝ} (hh : 0 < h) (x : ℝ) : x ≤ gridCeil h x := by
  have hc := mul_le_mul_of_nonneg_left (Int.le_ceil (x/h)) hh.le
  simpa only [gridCeil,← mul_div_assoc,mul_div_cancel_left₀ _ hh.ne'] using hc

theorem gridNearest_error {h : ℝ} (hh : 0 < h) (x : ℝ) :
    |gridNearest h x-x| ≤ h/2 := by
  have hr := mul_le_mul_of_nonneg_left (abs_sub_round (x/h)) hh.le
  have he : gridNearest h x-x = h*((round (x/h) : ℤ)-x/h) := by
    dsimp [gridNearest]
    field_simp
  rw [he,abs_mul,abs_of_pos hh,abs_sub_comm]
  simpa only [div_eq_mul_inv,one_mul] using hr

/-- Diagonal padding is applied to the weighted Holevo matrix. -/
def Score.gridRound (M : Score) (h : ℝ) : Score where
  mA := gridCeil h M.mA+h
  mB := gridCeil h M.mB+h
  qR := gridNearest h M.qR
  qI := gridNearest h M.qI

theorem Score.gridRound_diagonal_margin (M : Score) {h : ℝ} (hh : 0 < h) :
    h ≤ (M.gridRound h).mA-M.mA ∧ h ≤ (M.gridRound h).mB-M.mB := by
  constructor <;> dsimp [Score.gridRound] <;>
    linarith [le_gridCeil hh M.mA,le_gridCeil hh M.mB]

/-- Both correlation coordinates retain their half-grid errors. -/
theorem Score.gridRound_correlation_error (M : Score) {h : ℝ} (hh : 0 < h) :
    |(M.gridRound h).qR-M.qR| ≤ h/2 ∧ |(M.gridRound h).qI-M.qI| ≤ h/2 :=
  ⟨gridNearest_error hh M.qR,gridNearest_error hh M.qI⟩

end CVQKD.HolevoScore


