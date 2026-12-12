-- Prove2me | Definitions.hex_ea.hex_a0.Def_MUT_LongRunLaws
-- name    : MUT_LongRunLaws
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:07:47.408916+00:00
-- url     : https://prove2.me/theorems/eaa0a4bd-f115-5398-b778-6be06043a3a9
-- title:
--   Iterated finite kernels and stationary laws
-- statement:
--   The kernel iterator includes the initial law at time zero and successively multiplies by the finite row kernel. Stationarity includes normalization and nonnegativity, not only the fixed-point equation.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, selected explicit finite-model extension, 2026-12-02. https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/tree/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book . The proposal specifies the exact hypotheses and does not claim to settle the broader biological question.

import Definitions.hex_45.hex_9c.Def_MUT_FiniteLaws
open scoped BigOperators
noncomputable section
namespace MindUploadingTheory
def iterateFiniteKernel {X : Type} [Fintype X] (P : X → X → ℝ)
    (mu : X → ℝ) : ℕ → (X → ℝ)
  | 0 => mu
  | n+1 => finiteChannelOutput (iterateFiniteKernel P mu n) P
def IsFiniteStationary {X : Type} [Fintype X] (P : X → X → ℝ) (pi : X → ℝ) : Prop :=
  IsFiniteLaw pi ∧ finiteChannelOutput pi P = pi
end MindUploadingTheory


