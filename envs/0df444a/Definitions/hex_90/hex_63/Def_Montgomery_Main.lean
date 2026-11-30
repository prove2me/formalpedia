-- Prove2me | Definitions.hex_90.hex_63.Def_Montgomery_Main
-- name    : Montgomery_Main
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T10:56:46.961246+00:00
-- url     : https://prove2.me/theorems/90633f0b-1266-5be3-8895-a1a2517221a9
-- title:
--   Main
-- statement:
--   Definitions and structural lemmas for Main, from Juan Pablo Traverso Gianini (jtraverso/montgomery-fractional-clique-decompositions; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Montgomery's fractional clique decompositions of dense partite graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Main.lean

module
public import Definitions.hex_c5.hex_66.Def_Montgomery_Clique
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
def Divisible (G : SimpleGraph V) [DecidableRel G.Adj] (part : V → Fin r) : Prop :=
  ∀ v i j, i ≠ part v → j ≠ part v → #(nbrIn G part v i) = #(nbrIn G part v j)
def eBetween (G : SimpleGraph V) [DecidableRel G.Adj] (part : V → Fin r) (i j : Fin r) : ℕ :=
  ∑ v ∈ P part i, #(nbrIn G part v j)
def oth (hr : 2 ≤ r) (i : Fin r) : Fin r :=
  if i = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
end Montgomery


