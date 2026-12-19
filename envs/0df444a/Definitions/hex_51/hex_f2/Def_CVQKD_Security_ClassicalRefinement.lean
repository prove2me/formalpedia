-- Prove2me | Definitions.hex_51.hex_f2.Def_CVQKD_Security_ClassicalRefinement
-- name    : CVQKD_Security_ClassicalRefinement
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:24.225851+00:00
-- url     : https://prove2.me/theorems/51f28db4-ce24-53bc-8004-446825e56f9d
-- title:
--   CVQKD Gaussian definitions for Security / ClassicalRefinement
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Security.ClassicalRefinement` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Retain an actual Option-valued decoded output in a finite classical kernel. Existence on accepted support is proved by callers, not silently totalised. Specifically, it provides `refineSome` (1 declaration in total).
--
--   Mathematically, these definitions belong to the formalized continuous-variable quantum key distribution infrastructure layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Security.ClassicalRefinement` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Security/ClassicalRefinement.lean#L15-L31

import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_bf.hex_77.Def_CVQKD_Parallel_Reconciliation_PrehashSeeded

/-! Retain an actual Option-valued decoded output in a finite classical kernel.
Existence on accepted support is proved by callers, not silently totalised. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexOrder
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Parallel.Reconciliation.FiniteClassicalKernel
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

variable {X I A : Type*} [MeasurableSpace X] [Fintype I] [Fintype A] [DecidableEq A]
  [MeasurableSpace (Option A)] [MeasurableSingletonClass (Option A)]

/-- Retain only actual successful decoder outputs. A `none` output contributes
no mass. The accepted-support theorem below proves when this loses no mass. -/
def refineSome (K : FiniteClassicalKernel X I) (guess : I → X → Option A)
    (hg : ∀ i, Measurable (guess i)) : FiniteClassicalKernel X (A × I) where
  weight ai x := if guess ai.2 x = some ai.1 then K.weight ai.2 x else 0
  measurable ai := Measurable.ite
    ((measurableSet_singleton (some ai.1)).preimage (hg ai.2))
    (K.measurable ai.2) measurable_const
  nonneg ai x := by split_ifs <;> simp [K.nonneg]
  total_le_one x := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply le_trans _ (K.total_le_one x)
    apply Finset.sum_le_sum
    intro i _
    cases h : guess i x with
    | none => simpa only [h, reduceCtorEq, ite_false, Finset.sum_const_zero] using K.nonneg i x
    | some a => simp [h]

end CVQKD.Parallel.Reconciliation.FiniteClassicalKernel


