-- Prove2me | Definitions.hex_c6.hex_70.Def_CVQKD_Parallel_Probability_ConfidenceCore
-- name    : CVQKD_Parallel_Probability_ConfidenceCore
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:12:58.599895+00:00
-- url     : https://prove2.me/theorems/c6704f90-9f17-59dd-bdbe-da62c6bbbc94
-- title:
--   CVQKD Gaussian definitions for Parallel / Probability / ConfidenceCore
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.Probability.ConfidenceCore` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Literal scalar confidence region and its topology. There is no law or independence assumption and no actual-component model in this module. Specifically, it provides `isClosed_physicalParameters`, `kappaMinus`, `kappaMinus_pos`, `physicalParameters`, `sixForm`, `sixForm_one`, `sixForm_zero` (7 declarations in total).
--
--   Mathematically, these definitions belong to the parallel clipping assembly, confidence bounds, reconciliation, and leftover hashing layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.Probability.ConfidenceCore` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/Probability/ConfidenceCore.lean#L14-L60

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.Compact

/-! Literal scalar confidence region and its topology. There is no law or
independence assumption and no actual-component model in this module. -/
noncomputable section
open MeasureTheory Set
namespace CVQKD.Parallel.Probability

/-- X, Y, X+Y, X-Y, X+iY, X-iY, respectively. -/
def sixForm (j : Fin 6) (e : Fin 4 → ℝ) : ℝ :=
  ![e 0, e 1, e 0 + e 1 + 2 * e 2, e 0 + e 1 - 2 * e 2,
    e 0 + e 1 - 2 * e 3, e 0 + e 1 + 2 * e 3] j

def kappaMinus (n : ℕ) (u : ℝ) : ℝ := 1 - Real.sqrt (2 * u / (n : ℝ))

/-- The full physical family, including pure boundaries. -/
def physicalParameters : Set (Fin 4 → ℝ) :=
  {g | 1 ≤ g 0 ∧ 1 ≤ g 1 ∧
    4 * (g 2 ^ 2 + g 3 ^ 2) ≤
      (2 * g 0 - 1) * (2 * g 1 - 1) - 1 - |2 * g 0 - 2 * g 1|}

@[simp] theorem sixForm_zero (e : Fin 4 → ℝ) : sixForm 0 e = e 0 := rfl
@[simp] theorem sixForm_one (e : Fin 4 → ℝ) : sixForm 1 e = e 1 := rfl

theorem kappaMinus_pos (n : ℕ) {u : ℝ} (hu : 0 < u) (hun : u < (n : ℝ) / 2) :
    0 < kappaMinus n u := by
  have hn : 0 < (n : ℝ) := by linarith
  have hq : 2 * u / (n : ℝ) < 1 := (div_lt_one hn).mpr (by linarith)
  have hs : Real.sqrt (2 * u / (n : ℝ)) < 1 := by
    exact (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hq)
  exact sub_pos.mpr hs

/-- Physicality is a closed finite set of scalar inequalities. -/
theorem isClosed_physicalParameters : IsClosed physicalParameters := by
  have h0 : IsClosed {g : Fin 4 → ℝ | 1 ≤ g 0} := isClosed_le continuous_const (by fun_prop)
  have h1 : IsClosed {g : Fin 4 → ℝ | 1 ≤ g 1} := isClosed_le continuous_const (by fun_prop)
  have hc : IsClosed {g : Fin 4 → ℝ | 4 * (g 2 ^ 2 + g 3 ^ 2) ≤
      (2 * g 0 - 1) * (2 * g 1 - 1) - 1 - |2 * g 0 - 2 * g 1|} :=
    isClosed_le (by fun_prop) (by fun_prop)
  exact h0.inter (h1.inter hc)

end CVQKD.Parallel.Probability


