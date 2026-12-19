-- Prove2me | Definitions.hex_6b.hex_cf.Def_CVQKD_Parallel_Reconciliation_PrehashVerification
-- name    : CVQKD_Parallel_Reconciliation_PrehashVerification
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:04.089705+00:00
-- url     : https://prove2.me/theorems/6bcfda54-0bfb-5fe7-ba04-58d9141856ec
-- title:
--   CVQKD Gaussian definitions for Parallel / Reconciliation / PrehashVerification
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.Reconciliation.PrehashVerification` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Independent verification is sampled after a fixed decoder guess. The proof averages the finite two-universal collision bound against the arbitrary full density, retaining Eve and every continuous honest correlation. Specifically, it provides `verificationBadWeight`, `wrongVerificationSet` (2 declarations in total).
--
--   Mathematically, these definitions belong to the parallel clipping assembly, confidence bounds, reconciliation, and leftover hashing layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.Reconciliation.PrehashVerification` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/Reconciliation/PrehashVerification.lean#L20-L28

import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel

/-! Independent verification is sampled after a fixed decoder guess. The
proof averages the finite two-universal collision bound against the arbitrary
full density, retaining Eve and every continuous honest correlation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap

variable {X Z F T E : Type*} [MeasurableSpace X] [Fintype Z] [Fintype F]
  [MeasurableSpace Z] [MeasurableSingletonClass Z]
  [MeasurableSpace (Option Z)] [MeasurableSingletonClass (Option Z)]
  [MeasurableSpace T] [MeasurableSingletonClass T]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]
  {μ : Measure X}

/-- The decoder's output has no seed argument. `none` is decoding failure. -/
def wrongVerificationSet (raw : X → Z) (guess : X → Option Z)
    (hash : F → Z → T) (f : F) : Set X :=
  {x | ∃ z, guess x = some z ∧ raw x ≠ z ∧ hash f (raw x) = hash f z}

/-- Later acceptance can only reduce this incorrect-collision event. -/
def verificationBadWeight (p : F → ℝ) (raw : X → Z) (guess : X → Option Z)
    (hash : F → Z → T) (a : F → X → ℝ) (f : F) (x : X) : ℝ :=
  p f * (wrongVerificationSet raw guess hash f).indicator (a f) x

/- The scoped unusedSectionVars settings retain the exact hypotheses of
the reviewed W4 handoff; they do not relax proof or axiom checking. -/

end CVQKD.Parallel.Reconciliation


