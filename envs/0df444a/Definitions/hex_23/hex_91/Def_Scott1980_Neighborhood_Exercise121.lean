-- Prove2me | Definitions.hex_23.hex_91.Def_Scott1980_Neighborhood_Exercise121
-- name    : Scott1980_Neighborhood_Exercise121
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:48:46.783936+00:00
-- url     : https://prove2.me/theorems/239197fb-3741-502b-b0e1-294c506e1c87
-- title:
--   Exercise121
-- statement:
--   Definitions and structural lemmas for Exercise121, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise121.lean

import Definitions.hex_35.hex_fd.Def_Scott1980_Neighborhood_Theorem110
set_option autoImplicit true
namespace Scott1980.Neighborhood
namespace NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)
def IsComplete {β : Type*} (V' : NeighborhoodSystem β) : Prop :=
  ∀ y : V'.Element, ∃! b : β, ∀ S, V'.mem S → (y.mem S ↔ b ∈ S)
def filterFixedBy (x : V.Element) : V.tokenSystem.Element := V.toToken x
end NeighborhoodSystem
end Scott1980.Neighborhood


