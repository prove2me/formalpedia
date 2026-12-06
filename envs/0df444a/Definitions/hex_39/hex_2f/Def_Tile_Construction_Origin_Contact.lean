-- Prove2me | Definitions.hex_39.hex_2f.Def_Tile_Construction_Origin_Contact
-- name    : Tile_Construction_Origin_Contact
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:24:27.596689+00:00
-- url     : https://prove2.me/theorems/392fb289-ad2b-5c4d-90b4-aa7f48b35f34
-- title:
--   Tile.Construction.Origin.Contact
-- statement:
--   ORIGIN: a linear contact checker over the coded rows, and its soundness.
--
--   Definition layer of module `Tile.Construction.Origin.Contact` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Origin/Contact.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_f1.hex_99.Def_Tile_Construction_Origin_OrientLit

set_option autoImplicit false

namespace Tile.Construction.Origin.Contact

noncomputable section

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.IndexTree

open Tile.Checker.TreeStock (TileRow blankRow xm xp ym yp zm zp)

open Tile.Construction.Family.OriginEProbeData (nativeRowsTree)

open Tile.Construction.Origin.LabelChars (tall)

open Tile.Construction.Origin.Codebook

/-- The sender face of code `c`, read from the fixed candidate mask
(`Tile.Construction.Origin.OrientLit`). The check below validates it; its soundness holds for any
`outAt`. -/
def outAt (c : Nat) : Nat := Tile.Construction.Origin.OrientLit.outAtL c

/-- The opposite face index. -/
def oppI (k : Nat) : Nat := if k % 2 = 0 then k + 1 else k - 1

/-- Face `k` with face code `c` receives. -/
def faceIn (k c : Nat) : Bool := c != 0 && outAt (c - 1) == oppI k

/-- Face `k` with face code `c` is blank, or a code below `18125` that sends or receives. -/
def faceOK (k c : Nat) : Bool :=
  c == 0 || (decide (c ≤ 18125) && (outAt (c - 1) == k || outAt (c - 1) == oppI k))

/-- The local check of one row. -/
def rowOK (r : TileRow) : Bool :=
  faceOK 0 r.xmCode && faceOK 1 r.xpCode && faceOK 2 r.ymCode && faceOK 3 r.ypCode &&
    faceOK 4 r.zmCode && faceOK 5 r.zpCode &&
    ((faceIn 0 r.xmCode).toNat + (faceIn 1 r.xpCode).toNat + (faceIn 2 r.ymCode).toNat +
      (faceIn 3 r.ypCode).toNat + (faceIn 4 r.zmCode).toNat + (faceIn 5 r.zpCode).toNat == 1)

/-- Every face code of the row is at most `n`. -/
def codesLe (n : Nat) (r : TileRow) : Bool :=
  decide (r.xmCode ≤ n) && decide (r.xpCode ≤ n) && decide (r.ymCode ≤ n) &&
    decide (r.ypCode ≤ n) && decide (r.zmCode ≤ n) && decide (r.zpCode ≤ n)

/-- **The ORIGIN contact checker**: one pass over the probe/race rows, one over the RET/CD′
rows, and the sender faces of the seal port (`zp`) and of the gate input (`ym`). -/
def originCheck : Bool :=
  nativeRowsTree.wfB && decide (nativeRowsTree.size = 17842) &&
    tall (fun r => rowOK r && codesLe 17931 r) nativeRowsTree &&
    rcRows.all rowOK && decide (outAt cS = 5) && decide (outAt cG = 2)

/-- The face index of a direction. -/
def idx (q : Direction 3) : Nat :=
  if q = xm then 0 else if q = xp then 1 else if q = ym then 2 else if q = yp then 3 else
  if q = zm then 4 else 5

/-- The six directions in index order. -/
def dirs : List (Direction 3) := [xm, xp, ym, yp, zm, zp]

/-- **The input face** of a row. -/
def inp (r : TileRow) : Direction 3 :=
  (dirs.find? fun q => faceIn (idx q) (r.code q)).getD xm

open Tile.Construction.Origin.Orient (rowAt)

/-- The number of ORIGIN rows: 17,842 probe/race rows and 195 RET/CD′ rows. -/
abbrev rowCount : Nat := 18037

end

end Tile.Construction.Origin.Contact


