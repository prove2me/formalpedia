-- Prove2me | Definitions.hex_01.hex_51.Def_Montgomery_MoveAll
-- name    : Montgomery_MoveAll
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T10:43:57.157449+00:00
-- url     : https://prove2.me/theorems/015194a1-e43a-42e7-8971-0398dec18fba
-- title:
--   Move All
-- statement:
--   Definitions and structural lemmas for Move All, from Juan Pablo Traverso Gianini (jtraverso/montgomery-fractional-clique-decompositions; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Montgomery's fractional clique decompositions of dense partite graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/MoveAll.lean

module
public import Definitions.hex_7d.hex_2a.Def_Montgomery_Move
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
structure Corrections (G : SimpleGraph V) [DecidableRel G.Adj] (part : V → Fin r) (zv : V → ℝ)
    (z : V → V → ℝ) : Prop where
  symm : ∀ p q, z p q = z q p
  abs_le : ∀ p q, G.Adj p q → |z p q| ≤ 1
  sum_eq : ∀ v i, i ≠ part v → ∑ u ∈ nbrIn G part v i, z v u = zv v
noncomputable def moveAllBound (G : SimpleGraph V) [DecidableRel G.Adj] (part : V → Fin r)
    (n : ℕ) (W K : Finset V) : ℝ :=
  if #(K ∩ W) = 0 then 15 * n ^ 2 * r ^ 2 / k G part univ
  else if #(K ∩ W) = 1 then 51 * n ^ 3 * r ^ 2 / (#W * k G part univ)
  else 45 * n ^ 4 * r ^ 2 * #(K ∩ W) ^ 2 / (#W ^ 2 * k G part univ)
end Montgomery


