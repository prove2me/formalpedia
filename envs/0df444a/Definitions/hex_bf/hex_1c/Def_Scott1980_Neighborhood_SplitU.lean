-- Prove2me | Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
-- name    : Scott1980_Neighborhood_SplitU
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T21:51:53.142641+00:00
-- url     : https://prove2.me/theorems/bf1c979c-d225-52fb-987d-0f78df0b5775
-- title:
--   Split U
-- statement:
--   Definitions and structural lemmas for Split U, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean

import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
set_option autoImplicit true
namespace Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem
def qpClipLt (m : ℚ) (p : ℚ × ℚ) : ℚ × ℚ := (p.1, p.2 ⊓ m)
def qpClipGe (m : ℚ) (p : ℚ × ℚ) : ℚ × ℚ := (p.1 ⊔ m, p.2)
def clipLtCode (t : ℕ) : ℕ :=
  Nat.pair t.unpair.2.unpair.1 (ratMinCode (Nat.pair t.unpair.2.unpair.2 t.unpair.1))
def clipGeCode (t : ℕ) : ℕ :=
  Nat.pair (ratMaxCode (Nat.pair t.unpair.2.unpair.1 t.unpair.1)) t.unpair.2.unpair.2
def clipLtListCode (m c : ℕ) : ℕ := flatMapCode (fun t => Nat.pair (clipLtCode t) 0 + 1) m c
def clipGeListCode (m c : ℕ) : ℕ := flatMapCode (fun t => Nat.pair (clipGeCode t) 0 + 1) m c
def firstElemCode (c : ℕ) : ℕ := (c - 1).unpair.1
def splitMidCode (n : ℕ) : ℕ := ratMidCode (firstElemCode (canonCode n))
def splitULeft (n : ℕ) : ℕ := clipLtListCode (splitMidCode n) (canonCode n)
def splitURight (n : ℕ) : ℕ := clipGeListCode (splitMidCode n) (canonCode n)
end Scott1980.Neighborhood


