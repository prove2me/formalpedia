-- Prove2me | Definitions.hex_82.hex_b7.Def_CVQKD_Parallel_Reconciliation_PrehashLeakage
-- name    : CVQKD_Parallel_Reconciliation_PrehashLeakage
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:06.389983+00:00
-- url     : https://prove2.me/theorems/82b7ae3f-a579-5218-9d1e-0dd4b01b7526
-- title:
--   CVQKD Gaussian definitions for Parallel / Reconciliation / PrehashLeakage
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.Reconciliation.PrehashLeakage` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Finite transcript leakage from an actual continuous honest extension. The entire old public record `C`, independent seed `F`, and data-dependent message `M` are retained. The seed law is included in the normalized reference; only the message alphabet is charged. Specifically, it provides `leakedOutput`, `leakedReference`, `leakedReference_positive` (3 declarations in total).
--
--   Mathematically, these definitions belong to the parallel clipping assembly, confidence bounds, reconciliation, and leftover hashing layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.Reconciliation.PrehashLeakage` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/Reconciliation/PrehashLeakage.lean#L19-L38

import Definitions.hex_5e.hex_a3.Def_CVQKD_Parallel_Reconciliation_PrehashIntegral
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral

/-! Finite transcript leakage from an actual continuous honest extension.
The entire old public record `C`, independent seed `F`, and data-dependent
message `M` are retained. The seed law is included in the normalized reference;
only the message alphabet is charged. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap

variable {X Z C F M E : Type*} [MeasurableSpace X]
  [Fintype C] [Fintype F] [Fintype M] [Nonempty M]
  {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

/-- A finite transcript selection is applied while the honest record `X`
is still present. It may depend on the raw word, every old announcement,
the fixed seed and the new message. -/
def leakedOutput (p : F → ℝ) (a : Z → C → F → M → X → ℝ)
    (w : Z → C → X → HermitianTC E) (μ : Measure X) :
    Z → C → F → M → HermitianTC E :=
  fun z c f m => p f • densityIntegral (selectedDensity (a z c f m) (w z c)) μ

/-- Full normalized public reference. In the protocol `M` is the product
of the syndrome and verification tag alphabets, of size `2^(m+r_ver)`. -/
def leakedReference (p : F → ℝ) (σ : C → HermitianTC E) : C → F → M → HermitianTC E :=
  fun c f _ => (p f / Fintype.card M) • σ c

/- The scoped unusedSectionVars settings retain the exact hypotheses of
the reviewed W4 handoff; they do not relax proof or axiom checking. -/
set_option linter.unusedSectionVars false in
theorem leakedReference_positive (p : F → ℝ) (σ : C → HermitianTC E)
    (hp : ∀ f, 0 ≤ p f) (hσ : ∀ c, Positive (σ c)) (c : C) (f : F) (m : M) :
    Positive (leakedReference p σ c f m) :=
  (hσ c).smul (div_nonneg (hp f) (Nat.cast_nonneg _))

end CVQKD.Parallel.Reconciliation


