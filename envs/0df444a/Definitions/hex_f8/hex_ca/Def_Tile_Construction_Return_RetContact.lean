-- Prove2me | Definitions.hex_f8.hex_ca.Def_Tile_Construction_Return_RetContact
-- name    : Tile_Construction_Return_RetContact
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T08:28:38.449994+00:00
-- url     : https://prove2.me/theorems/f8cab378-f9b0-4ec7-be5d-cb614dd61692
-- title:
--   Tile.Construction.Return.RetContact
-- statement:
--   RET and RET_SIDE: a linear contact checker over the RET rows, and its soundness.
--
--   Definition layer of module `Tile.Construction.Return.RetContact` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Return/RetContact.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_80.hex_a8.Def_Tile_Construction_Return_RetRows
import Definitions.hex_0b.hex_5d.Def_Tile_Construction_Return_KeyedReturnContact_grp

set_option autoImplicit false

namespace Tile.Construction.Return.RetContact

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Return.Generated (Label inventoryTileAt)

open Tile.Construction.Return.RetNativeJ (rotD fN)

open Tile.Construction.Return.RetLabels

open Tile.Construction.Return.RetRows

open Tile.Construction.Race.Race55Source (BaseLabel Role nativeTile)

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

def dirOf : ℕ → Option (Direction 3)
  | 0 => some Tile.Construction.Return.Generated.xm
  | 1 => some Tile.Construction.Return.Generated.xp
  | 2 => some Tile.Construction.Return.Generated.ym
  | 3 => some Tile.Construction.Return.Generated.yp
  | 4 => some Tile.Construction.Return.Generated.zm
  | 5 => some Tile.Construction.Return.Generated.zp
  | _ => none

/-- The face index of the opposite face. -/
def oppIdx (d : ℕ) : ℕ := if d % 2 = 0 then d + 1 else d - 1

/-- Row `k` may take input face `e`: the face exists and is nonblank. -/
def faceOn (k e : ℕ) : Bool :=
  match dirOf e with
  | some d => (inventoryTileAt k d).isSome
  | none => false

/-- The propagation state: the input face of each row (`6`: none so far) and the queue. -/
abbrev PState := (ℕ → ℕ) × List ℕ

/-- Give the unassigned row `k` (other than the removed row `199`) the input face `e`, if that face
is nonblank, and queue it. -/
def assign (p : PState) (k e : ℕ) : PState :=
  if p.1 k = 6 && k != 199 && faceOn k e then (fun j => if j = k then e else p.1 j, p.2 ++ [k])
  else p

/-- Row `i` sends on every nonblank face `d` other than its input: every row of the receiver
bucket of `(d.opposite, c)` for its label `c` receives there. -/
def visit (p : PState) (i : ℕ) : PState :=
  (List.range 6).foldl (fun p d =>
    if d = p.1 i then p else
    match dirOf d with
    | none => p
    | some dd =>
      match inventoryTileAt i dd with
      | none => p
      | some c =>
        (indexBucket (Tile.Construction.Return.Generated.directionRows dd.opposite)
            (c.val + 1)).toList.foldl
          (fun p k => if k = i then p else assign p k (oppIdx d)) p) p

/-- The propagation, one queued row per step. -/
def propagate : ℕ → PState → (ℕ → ℕ)
  | 0, p => p.1
  | _ + 1, (f, []) => f
  | n + 1, (f, i :: q) => propagate n (visit (f, q) i)

/-- The start: row `150` has input `xp` (fed by RACE55 `ain0`). -/
def start : PState := (fun j => if j = 150 then 1 else 6, [150])

/-- The input face of each RET row (`0 … 5` for `xm, xp, ym, yp, zm, zp`, `6`: none): the
propagation from row `150`. -/
def predList : List ℕ := (List.range 305).map (propagate 400 start)

/-- Every assigned face is a nonblank face of its row. -/
def Inv (f : ℕ → ℕ) : Prop := ∀ k, f k ≠ 6 → faceOn k (f k) = true

/-- The assigned input face of row `k`. -/
def predOf (k : ℕ) : Option (Direction 3) := dirOf (predList.getD k 6)

/-- The six directions in row order. -/
def directions : List (Direction 3) :=
  [Tile.Construction.Return.Generated.xm, Tile.Construction.Return.Generated.xp,
      Tile.Construction.Return.Generated.ym,
    Tile.Construction.Return.Generated.yp, Tile.Construction.Return.Generated.zm,
        Tile.Construction.Return.Generated.zp]

/-- The label codes of the RET_START edges. -/
def startCodes : List ℕ := (List.finRange 91).map fun k => (code (.startEdge k)).val

/-- The local property of a non-input face `d` carrying label `c`. -/
def faceOK (d : Direction 3) (c : Label) : Bool :=
  decide (RetNs (stripped c)) && decide (c.val ≠ 41) && decide (c.val ∉ startCodes) &&
    decide (c.val = 276 → d.opposite = Tile.Construction.Return.Generated.xp) &&
    decide (c.val = 286 → d.opposite = Tile.Construction.Return.Generated.yp) &&
    (indexBucket (Tile.Construction.Return.Generated.directionRows d.opposite)
        (c.val + 1)).toList.all
      fun k => decide (k < 305) &&
        match predOf k with
        | some q => decide (q = d.opposite)
        | none => true

/-- The local property of row `i` with input face `p`. -/
def rowOK (i : ℕ) (p : Direction 3) : Bool :=
  directions.all fun d => decide (d = p) ||
    match inventoryTileAt i d with
    | none => true
    | some c => faceOK d c

/-- **The RET contact checker**: one pass over the rows. -/
def retCheck : Bool :=
  ((w11 ++ realC ++ realD).all fun i => i.val == 199 || (predOf i.val).isSome) &&
    (List.range 305).all fun i =>
      match predOf i with
      | some p => rowOK i p
      | none => true

end Tile.Construction.Return.RetContact


