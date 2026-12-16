-- Prove2me | Definitions.hex_80.hex_ba.Def_Sublemma_GraphCounting_pOK
-- name    : Sublemma_GraphCounting_pOK
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-16T05:01:43.313487+00:00
-- url     : https://prove2.me/theorems/80baf301-cd22-541c-9b1a-5f1189594480
-- title:
--   Consecutive path constraint predicate
-- statement:
--   Given a binary constraint $R$ on $C$ and a length-$n$ sequence $f : \text{Fin}\, n \to C$, asserts that every pair of consecutive entries satisfies $R(f(i), f(i+1))$.
-- source:
--   https://github.com/1-13rm0d/sublemma/blob/main/lemmas/Sublemma/Combinatorics/GraphCounting.lean

import Mathlib.Data.Fin.Basic

namespace Sublemma.Combinatorics.GraphCounting
/-- Consecutive positions satisfy `R`, in order. -/
def pOK {C : Type*} (R : C → C → Prop) {n : ℕ} (f : Fin n → C) : Prop :=
  ∀ i j : Fin n, i.val + 1 = j.val → R (f i) (f j)
end Sublemma.Combinatorics.GraphCounting


