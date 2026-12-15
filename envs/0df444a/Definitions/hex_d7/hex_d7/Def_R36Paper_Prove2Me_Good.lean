-- Prove2me | Definitions.hex_d7.hex_d7.Def_R36Paper_Prove2Me_Good
-- name    : R36Paper_Prove2Me_Good
-- status  : Definition
-- author  : @mandolin
-- created : 2026-12-15T12:44:21.328237+00:00
-- url     : https://prove2.me/theorems/d7d71f81-75b6-5fb5-93f6-fd9769920aaf
-- title:
--   Triangle-free red graph without an independent six-set
-- statement:
--   For a finite simple graph G, Good G means that no three vertices form a triangle and that every independent finite vertex set has at most five elements. Red is adjacency and black is non-adjacency. This packages the hypothesis of a prospective counterexample; the order 18 is imposed separately.
-- source:
--   Wang Mite, Two Short Proofs of the Upper Bound R(3,6) ≤ 18, v1.1, https://hexagonmath.org/2612.02300v1, §§1–2, counterexample setup, PDF p. 2 (https://mandolin.github.io/mandolin-maths-base/ramsey/r36/papers/r36-two-short-proofs-v1.1-en.pdf#page=2).

import Mathlib.Combinatorics.SimpleGraph.Clique

open SimpleGraph Finset

namespace R36Paper.Prove2Me

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

structure Good (G : SimpleGraph V) : Prop where
  tri : ∀ {a b c : V}, G.Adj a b → G.Adj a c → ¬ G.Adj b c
  ind : ∀ S : Finset V, (∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) → S.card ≤ 5

end R36Paper.Prove2Me


