-- Prove2me | Definitions.hex_91.hex_aa.Def_Montgomery_Counting
-- name    : Montgomery_Counting
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T10:24:29.689897+00:00
-- url     : https://prove2.me/theorems/91aabebd-e16a-575b-8587-8e1f92e8d05a
-- title:
--   Counting
-- statement:
--   Definitions and structural lemmas for Counting, from Juan Pablo Traverso Gianini (jtraverso/montgomery-fractional-clique-decompositions; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Montgomery's fractional clique decompositions of dense partite graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Counting.lean

module
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
structure Dense (G : SimpleGraph V) [DecidableRel G.Adj] (part : V → Fin r) (n : ℕ) (δ : ℝ) :
    Prop where
  partite : IsPartite G part
  card_part : ∀ i, #(P part i) = n
  deg : ∀ v j, j ≠ part v → (1 - δ) * n ≤ #(nbrIn G part v j)
  δ_nonneg : 0 ≤ δ
def ext (G : SimpleGraph V) [DecidableRel G.Adj] (part : V → Fin r) (t : Finset V) (i : Fin r) :
    Finset V :=
  {x ∈ P part i | ∀ y ∈ t, G.Adj y x}
def zPair (r : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : ℕ :=
  #{K ∈ G.cliqueFinset r | x ∈ K ∧ y ∈ K}
def zVert (r : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : ℕ :=
  #{K ∈ G.cliqueFinset r | x ∈ K}
end Montgomery


