-- Prove2me | Definitions.hex_83.hex_00.Def_Tile_Construction_Select_Side
-- name    : Tile_Construction_Select_Side
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:12:52.68752+00:00
-- url     : https://prove2.me/theorems/83000ab8-0485-43e6-800f-fee1cc11c6e4
-- title:
--   Tile.Construction.Select.Side
-- statement:
--   The side digit of the BF machine.
--
--   Definition layer of module `Tile.Construction.Select.Side` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/Side.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/


set_option autoImplicit false

namespace Tile.Construction.Select.Select.BFSide

/-- The option rows `(index, options)` that bit `0` of the side digit sets (states `961` and
`2836`). -/
def bit0Rows : List (Nat × List (Bool × Nat)) :=
  [(1922, [(false, 1502)]), (1923, [(true, 1501)]), (5672, [(false, 1500)]), (5673, [(true, 1964)])]

/-- The option rows `(index, options)` that bit `1` of the side digit sets (state `428`). -/
def bit1Rows : List (Nat × List (Bool × Nat)) :=
  [(856, [(false, 652)]), (857, [(true, 653)])]

/-- Overwrite the given rows of an option table. -/
def setRows (t : List (List (Bool × Nat))) (rows : List (Nat × List (Bool × Nat))) :
    List (List (Bool × Nat)) :=
  rows.foldl (fun t r => t.set r.1 r.2) t

/-- The option table of side `d`, from the side-`0` table `base`. -/
def optTable (base : List (List (Bool × Nat))) (d : Nat) : List (List (Bool × Nat)) :=
  setRows (setRows base (if d % 2 = 1 then bit0Rows else []))
      (if d / 2 % 2 = 1 then bit1Rows else [])

end Tile.Construction.Select.Select.BFSide


