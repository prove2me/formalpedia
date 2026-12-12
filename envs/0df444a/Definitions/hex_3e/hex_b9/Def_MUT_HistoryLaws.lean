-- Prove2me | Definitions.hex_3e.hex_b9.Def_MUT_HistoryLaws
-- name    : MUT_HistoryLaws
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T17:48:37.90045+00:00
-- url     : https://prove2.me/theorems/3eb9554b-4700-5e01-bcbe-a5fbedae9f58
-- title:
--   Finite histories and their observed trajectory laws
-- statement:
--   Given initial weights μ and a history-dependent kernel P, a length T+1 state path s has weight μ(s₀) times the product of P(s₀,…,s_t)(s_{t+1}) for t=0,…,T−1. The observed path law sums these weights over state paths whose componentwise readout equals a given observation path. The empty product at T=0 equals one.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), K06; finite histories with a shared history-dependent closed-loop rule. https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU ; pinned source: https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/tree/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book . This proposal explicitly selects the finite-alphabet formulation.

import Definitions.hex_45.hex_9c.Def_MUT_FiniteLaws
import Mathlib.Data.List.OfFn

open scoped BigOperators

noncomputable section

namespace MindUploadingTheory

def finiteHistoryPath {X : Type}
    (μ : X → ℝ) (P : List X → X → ℝ) (T : ℕ)
    (s : Fin (T + 1) → X) : ℝ :=
  μ (s 0) * ∏ t : Fin T,
    P ((List.ofFn s).take (t.val + 1)) (s t.succ)

def finiteObservedPath {X Y : Type} [Fintype X] [DecidableEq Y]
    (μ : X → ℝ) (P : List X → X → ℝ)
    (o : X → Y) (T : ℕ) (y : Fin (T + 1) → Y) : ℝ :=
  ∑ s : Fin (T + 1) → X,
    if (fun i => o (s i)) = y then finiteHistoryPath μ P T s else 0

end MindUploadingTheory


