-- Prove2me | Definitions.hex_7d.hex_2a.Def_Montgomery_Move
-- name    : Montgomery_Move
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T10:37:25.021123+00:00
-- url     : https://prove2.me/theorems/7d2a9add-4d14-5618-9d31-b009fa841aa8
-- title:
--   Move
-- statement:
--   Definitions and structural lemmas for Move, from Juan Pablo Traverso Gianini (jtraverso/montgomery-fractional-clique-decompositions; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Montgomery's fractional clique decompositions of dense partite graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Move.lean

module
public import Definitions.hex_e6.hex_bb.Def_Montgomery_Gadgets
public import Definitions.hex_06.hex_55.Def_Montgomery_Split
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
def NeighbourRich (G : SimpleGraph V) [DecidableRel G.Adj] (part : V → Fin r) (j : Fin r)
    (W : Finset V) : Prop :=
  (∀ x ∈ W, part x = j) ∧
    ∀ X : Finset V, (∀ x ∈ X, part x ≠ j) → #X ≤ r → #W ≤ 2 * #{y ∈ W | ∀ x ∈ X, G.Adj x y}
noncomputable def moveBound (G : SimpleGraph V) [DecidableRel G.Adj] (part : V → Fin r) (n : ℕ)
    (v : V) (z : V → ℝ) (W K : Finset V) : ℝ :=
  let C := n * ∑ u ∈ K with G.Adj v u, |z u| + 2 * ∑ u ∈ G.neighborFinset v, |z u|
  if v ∈ K then 2 * n * C / k G part univ
  else if (K ∩ W).Nonempty then 4 * n * C / (#W * k G part univ) else 0
end Montgomery


