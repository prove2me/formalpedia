-- Prove2me | Definitions.hex_1a.hex_48.Def_Montgomery_BlowUp
-- name    : Montgomery_BlowUp
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T11:04:44.689941+00:00
-- url     : https://prove2.me/theorems/1a48bc7b-dcff-49d4-b229-8ea28cafb220
-- title:
--   Blow Up
-- statement:
--   Definitions and structural lemmas for Blow Up, from Juan Pablo Traverso Gianini (jtraverso/montgomery-fractional-clique-decompositions; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Montgomery's fractional clique decompositions of dense partite graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/BlowUp.lean

module
public import Definitions.hex_90.hex_63.Def_Montgomery_Main
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
def blowUp (G : SimpleGraph V) (r : ℕ) : SimpleGraph (V × Fin r) where
  Adj a b := a.2 ≠ b.2 ∧ G.Adj a.1 b.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
instance (G : SimpleGraph V) [DecidableRel G.Adj] : DecidableRel (blowUp G r).Adj :=
  fun a b => inferInstanceAs (Decidable (a.2 ≠ b.2 ∧ G.Adj a.1 b.1))
variable {G : SimpleGraph V} [DecidableRel G.Adj]
end Montgomery


