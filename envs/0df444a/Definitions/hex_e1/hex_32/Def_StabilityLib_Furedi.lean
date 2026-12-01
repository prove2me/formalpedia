-- Prove2me | Definitions.hex_e1.hex_32.Def_StabilityLib_Furedi
-- name    : StabilityLib_Furedi
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T02:22:45.409005+00:00
-- url     : https://prove2.me/theorems/e132cf0b-f964-587c-95b6-190633d6248a
-- title:
--   Furedi
-- statement:
--   Definitions and structural lemmas for Furedi, from Juan Pablo Traverso Gianini (jtraverso/graph-removal-lemma; see pinned Apache-2.0 LICENSE and source headers)'s pinned The graph removal lemma for every fixed graph in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/Furedi.lean

module
public import Mathlib
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset Fintype SimpleGraph
namespace Furedi
variable {V : Type*} [Fintype V]
section Aux
variable {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj]
def lhsCount (S : Finset W) (f : W → ℕ) : ℕ :=
  ∑ u ∈ S, ∑ v ∈ S, ((if G.Adj u v then 1 else 0) + (if G.Adj u v ∧ f u = f v then 1 else 0))
def rhsCount (S : Finset W) (f : W → ℕ) : ℕ :=
  ∑ u ∈ S, ∑ v ∈ S, if f u ≠ f v then 1 else 0
end Aux
end Furedi


