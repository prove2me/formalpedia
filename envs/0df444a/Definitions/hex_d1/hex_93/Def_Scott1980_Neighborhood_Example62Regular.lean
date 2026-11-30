-- Prove2me | Definitions.hex_d1.hex_93.Def_Scott1980_Neighborhood_Example62Regular
-- name    : Scott1980_Neighborhood_Example62Regular
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:42:35.548262+00:00
-- url     : https://prove2.me/theorems/d1939cb8-40b0-57b7-a7a2-f6a05fc67e24
-- title:
--   Example62 Regular
-- statement:
--   Definitions and structural lemmas for Example62 Regular, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example62Regular.lean

import Mathlib.Computability.MyhillNerode
set_option autoImplicit true
namespace Scott1980.Neighborhood
namespace Example62Regular
open Language
variable {n : ℕ}
abbrev Tree (n : ℕ) : Type := List (Fin n) → Bool
def pos (a : Tree n) : Bool := a []
def select (a : Tree n) (σ : List (Fin n)) : Tree n := fun τ => a (σ ++ τ)
def child (a : Tree n) (i : Fin n) : Tree n := select a [i]
def treeLang (a : Tree n) : Language (Fin n) := {σ | a σ = true}
def EventuallyPeriodic (a : Tree n) : Prop := (Set.range (select a)).Finite
end Example62Regular
end Scott1980.Neighborhood


