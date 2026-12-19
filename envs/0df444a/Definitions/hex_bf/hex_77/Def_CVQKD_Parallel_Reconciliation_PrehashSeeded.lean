-- Prove2me | Definitions.hex_bf.hex_77.Def_CVQKD_Parallel_Reconciliation_PrehashSeeded
-- name    : CVQKD_Parallel_Reconciliation_PrehashSeeded
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:02.578346+00:00
-- url     : https://prove2.me/theorems/bf77b7f8-1c9c-5dde-b010-9d058442cc90
-- title:
--   CVQKD Gaussian definitions for Parallel / Reconciliation / PrehashSeeded
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.Reconciliation.PrehashSeeded` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. A concrete finite classical transition: first sample an independent seed, then apply a fixed measurable deterministic output and acceptance rule. The resulting family retains the seed in its public index. Specifically, it provides `randomizedSelectionKernel` (1 declaration in total).
--
--   Mathematically, these definitions belong to the parallel clipping assembly, confidence bounds, reconciliation, and leftover hashing layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.Reconciliation.PrehashSeeded` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/Reconciliation/PrehashSeeded.lean#L39-L62

import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel

/-! A concrete finite classical transition: first sample an independent seed,
then apply a fixed measurable deterministic output and acceptance rule. The
resulting family retains the seed in its public index. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
open MeasureTheory
namespace CVQKD.Parallel.Reconciliation

variable {X J F : Type*} [MeasurableSpace X] [Fintype J] [Fintype F]
  [MeasurableSpace J] [MeasurableSingletonClass J]

/-- Independent private randomness is summed out after the prescribed output
is formed. In the actual protocol the private seed is `(raw target, F_ver)`,
and the output explicitly retains only the intended raw/public registers. -/
def randomizedSelectionKernel (p : F → ℝ) (hp : ∀ f, 0 ≤ p f) (hp1 : ∑ f, p f = 1)
    (out : F → X → J) (hout : ∀ f, Measurable (out f))
    (A : F → Set X) (hA : ∀ f, MeasurableSet (A f)) :
    FiniteClassicalKernel X J where
  weight j x := ∑ f, if x ∈ A f ∧ out f x = j then p f else 0
  measurable j := Finset.measurable_sum _ (fun f _ => Measurable.ite
    ((hA f).inter ((measurableSet_singleton j).preimage (hout f)))
    measurable_const measurable_const)
  nonneg j x := Finset.sum_nonneg (fun f _ => by split_ifs <;> simp [hp])
  total_le_one x := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ f, p f := by
        apply Finset.sum_le_sum
        intro f _
        by_cases hx : x ∈ A f
        · simp only [hx, true_and]
          simp
        · simp only [hx, false_and, if_false, Finset.sum_const_zero]
          exact hp f
      _ = 1 := hp1

end CVQKD.Parallel.Reconciliation


