-- Prove2me | Definitions.hex_56.hex_14.Def_Scott1980_Neighborhood_Theorem88i
-- name    : Scott1980_Neighborhood_Theorem88i
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T18:58:42.272959+00:00
-- url     : https://prove2.me/theorems/5614394e-f3dc-438c-834d-f967ba854666
-- title:
--   Theorem88i
-- statement:
--   Definitions and structural lemmas for Theorem88i, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88i.lean

import Definitions.hex_82.hex_45.Def_Scott1980_Neighborhood_Theorem88h
set_option autoImplicit true
namespace Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α} (P : ComputablePresentation V)
  (qChar cons : ℕ → ℕ)
def myStep (r e : ℕ) : ℕ :=
  selectFn (isOne (qChar e) * isOne (cons (Nat.pair r e.unpair.2)))
    (P.inter r e.unpair.2) r
def myFold (l : List ℕ) : ℕ := l.foldl (myStep P qChar cons) P.masterIdx
variable {P qChar cons}
variable (P qChar cons)
def myStepCode (w : ℕ) : ℕ := myStep P qChar cons w.unpair.2.unpair.1 w.unpair.1
def myFoldCode (c : ℕ) : ℕ := foldCode (myStepCode P qChar cons) 0 P.masterIdx c
end Scott1980.Neighborhood


