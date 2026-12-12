-- Prove2me | Definitions.hex_a9.hex_91.Def_MUT_FunctionalInformation
-- name    : MUT_FunctionalInformation
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:00:15.588882+00:00
-- url     : https://prove2.me/theorems/a99152cc-bbab-5342-89dd-84fcafa4772e
-- title:
--   Finite entropy, mutual information and random-access error
-- statement:
--   Entropy and mutual information use natural logarithms, with zero-weight terms evaluated as zero. The random-access error averages over uniform n-bit memories, a stochastic storage channel, and a queried bit; D(z,i) is the decoder's probability of outputting one.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), selected and explicitly specified extension (2026-12-02). https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/tree/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book . The exact finite-model scope is stated in this proposal; no full-paper formalization is claimed.

import Definitions.hex_45.hex_9c.Def_MUT_FiniteLaws
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Card
open scoped BigOperators
noncomputable section
namespace MindUploadingTheory
def finiteEntropy {X : Type} [Fintype X] (p : X → ℝ) : ℝ :=
  -∑ x, p x * Real.log (p x)
def finiteMutualInformation {X Z : Type} [Fintype X] [Fintype Z]
    (p : X → ℝ) (E : X → Z → ℝ) : ℝ :=
  ∑ x, ∑ z, p x * E x z * Real.log (E x z / finiteChannelOutput p E z)
def binaryEntropy (e : ℝ) : ℝ :=
  -(e * Real.log e + (1-e) * Real.log (1-e))
def randomAccessError {n : ℕ} {Z : Type} [Fintype Z]
    (E : (Fin n → Bool) → Z → ℝ) (D : Z → Fin n → ℝ) : ℝ :=
  (∑ x : Fin n → Bool, ∑ z, E x z *
    ∑ i : Fin n, (if x i then 1 - D z i else D z i)) / ((2:ℝ)^n * n)
end MindUploadingTheory


