-- Prove2me | Definitions.hex_b7.hex_da.Def_Tile_Construction_Seed_TreeKeyed
-- name    : Tile_Construction_Seed_TreeKeyed
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T02:34:42.165265+00:00
-- url     : https://prove2.me/theorems/b7da3ae8-81c8-5f3c-bffb-9d442e295231
-- title:
--   Tile.Construction.Seed.TreeKeyed
-- statement:
--   A keyed spanning-tree check for large seeds.
--
--   Definition layer of module `Tile.Construction.Seed.TreeKeyed` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Seed/TreeKeyed.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_37.hex_73.Def_Tile_Checker_FiniteSeedCertificate
import Definitions.hex_46.hex_a6.Def_Tile_Construction_Prefix_ReaderSeed
import Definitions.hex_29.hex_2b.Def_Tile_Construction_Prefix_PrefixReader

set_option autoImplicit false

namespace Tile.Construction.Seed.TreeKeyed

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.FiniteSeed

open Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.PrefixReader

/-- The stock row recorded for a coordinate triple (the first match). -/
def lookupKey (k : ℤ × ℤ × ℤ) : List ((ℤ × ℤ × ℤ) × Nat) → Option Nat
  | [] => none
  | e :: es => if e.1 = k then some e.2 else lookupKey k es

/-- **The keyed walk.**  `done` lists the coordinate triples and stock rows of
the cells already walked. -/
def walkKeyB (law : Model.InteractionLaw (GluePort Label)) :
    List ((ℤ × ℤ × ℤ) × Nat) → List (Position 3 × Nat) → List (ParentStep 3) → Bool
  | _, [], [] => true
  | done, c :: cs, s :: ss =>
      (match lookupKey (cellKey s.parent) done with
        | some rp =>
            decide (cellKey c.1 = cellKey (nbr s.parent s.direction)) &&
              decide (0 < bondStrength law (tileOf rp) (tileOf c.2) s.direction)
        | none => false) &&
      walkKeyB law ((cellKey c.1, c.2) :: done) cs ss
  | _, _, _ => false

/-- A coordinate triple. -/
abbrev Key := ℤ × ℤ × ℤ

/-- The column block of a triple. -/
def bucketOf (k : Key) : ℤ := k.1 / 32

/-- The triples of the first block labelled `i` (empty if there is none). -/
def bget : List (ℤ × List Key) → ℤ → List Key
  | [], _ => []
  | b :: bs, i => if b.1 = i then b.2 else bget bs i

/-- Membership through the index. -/
def kmem (B : List (ℤ × List Key)) (k : Key) : Bool := decide (k ∈ bget B (bucketOf k))

/-- **The index check**: every key is found through the index, and every block
lists only keys of the key list with that block label, which are distinct. -/
def indexCheckB (B : List (ℤ × List Key)) (keys : List Key) : Bool :=
  keys.all (fun k => kmem B k) &&
    B.all (fun b =>
      decide (keys.filter (fun k => decide (bucketOf k = b.1))).Nodup &&
        b.2.all (fun k => decide (k ∈ keys.filter (fun k' => decide (bucketOf k' = b.1)))))

end Tile.Construction.Seed.TreeKeyed


