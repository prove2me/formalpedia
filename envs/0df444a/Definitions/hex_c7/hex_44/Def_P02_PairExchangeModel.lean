-- Prove2me | Definitions.hex_c7.hex_44.Def_P02_PairExchangeModel
-- name    : P02_PairExchangeModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T21:19:55.05476+00:00
-- url     : https://prove2.me/theorems/c744997f-47a9-5eb7-9a2b-8f30405fef55
-- title:
--   Integer pair offsets and the distinct-index exchange condition
-- statement:
--   Defines offset u v i j as v(i,j) − u(i) − u(j), and states the implication from symmetry and exchange on pairwise distinct triples to an explicit common off-diagonal offset.
-- source:
--   P02 exchange argument, PairExchange.offsetConstant and PairExchange.pairAdditive. The explicit witness is retained in the conclusion.

import Lean

namespace PairExchange

def offset {α : Type} (u : α → Int) (v : α → α → Int) (i j : α) : Int :=
  v i j - u i - u j

def Statement : Prop :=
  ∀ {α : Type} [DecidableEq α] (u : α → Int) (v : α → α → Int),
    (∀ i j, v i j = v j i) →
    (∀ i j k, i ≠ j → i ≠ k → j ≠ k → v i k - v j k = u i - u j) →
    ∀ a b : α, a ≠ b →
    ∃ q : Int, q = offset u v a b ∧ ∀ i j, i ≠ j → v i j = u i + u j + q

end PairExchange


