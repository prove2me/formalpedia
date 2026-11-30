-- Prove2me | Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
-- name    : Scott1980_Neighborhood_MinLevel
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T20:20:43.660775+00:00
-- url     : https://prove2.me/theorems/c6383fe0-ad59-5af3-be58-a08805904a8e
-- title:
--   Min Level
-- statement:
--   Definitions and structural lemmas for Min Level, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/MinLevel.lean

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
set_option autoImplicit true
namespace Scott1980.Neighborhood
open Domain.Recursive
def isPeriodicMask (k j m : ℕ) : ℕ :=
  isZero ((myUpsample j k (myModPow2 m (2 ^ j)) - myModPow2 m (2 ^ k)) +
    (myModPow2 m (2 ^ k) - myUpsample j k (myModPow2 m (2 ^ j))))
def minLevel (k m : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun i ih => selectFn (isZero (i - ih)) (selectFn (isPeriodicMask k i m) i (i + 1)) ih) (k + 1)
def minMask (k m : ℕ) : ℕ := myModPow2 m (2 ^ minLevel k m)
def minLevelFold (k m N : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun i ih => selectFn (isZero (i - ih)) (selectFn (isPeriodicMask k i m) i (i + 1)) ih) N
end Scott1980.Neighborhood


