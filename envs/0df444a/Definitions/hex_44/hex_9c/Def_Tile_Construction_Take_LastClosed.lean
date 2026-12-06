-- Prove2me | Definitions.hex_44.hex_9c.Def_Tile_Construction_Take_LastClosed
-- name    : Tile_Construction_Take_LastClosed
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T06:47:24.57888+00:00
-- url     : https://prove2.me/theorems/449cb686-5982-53ae-8e80-439003826f37
-- title:
--   Tile.Construction.Take.LastClosed
-- statement:
--   `take_last` for the native data: the static half, and the two parent cells left.
--
--   Definition layer of module `Tile.Construction.Take.LastClosed` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Take/LastClosed.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_1a.hex_62.Def_Tile_Construction_Native_SeedRaw_grp
import Definitions.hex_ad.hex_0f.Def_Tile_Construction_Native_DispData_grp

set_option autoImplicit false

namespace Tile.Construction.Take.LastClosed

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select (Row Label Kind xp zp)

open Tile.Construction.Native.SelectClassifier (selectData commitKind commitTile renderSelect renderedCommit storeClass)

open Tile.Construction.Native.CommonSelectSourceDecoder (storeLabel SourceWrite StateName wrap_eq)

/-- The fixed head of a side-`d` source store label (31 characters up to `store[`). -/
def storeHead (d : Fin 4) : String :=
  "c43-r1-BF" ++ toString d.val ++ ":north[north17[base,store["

/-- **Carried codebook fact (one per parity; tables
`Tile.Construction.Family.SelectSpelling.evenTemplates`, `evenPrivate` for `odd = false`,
`oddTemplates`, `oddPrivate` for `odd = true`, filled from `stationNames`/`keyNames`).**  A
structured SELECT label whose side-`d` spelling is a source store label (`storeLabel`, read bit `0`,
tail `sa-sb`/`sa-sa2`) has one of the two read-zero commit store classes (`112`/`184` even,
`116`/`194` odd).  Off-line (`#eval` of the tables, not a Lean proof): the even templates with a
`store[` head are classes `112, 123, 184, 185, 235, 236`, the odd ones `7, 116, 127, 138, 194, 195,
196, 251, 252, 253`; all but the commit classes differ from `storeLabel` in the read bit or the
tail; no private entry has a `store[` head. -/
def SpellStoreClass (odd : Bool) : Prop :=
  ∀ (d : Fin 4) (l : Label) (p : Tile.Construction.Labels.SourceSpell.Parity) (bp : Bool)
      (s t : StateName),
    Tile.Construction.Family.SelectSpelling.spell d (odd, l) = storeLabel d p bp s t →
      ∃ bp', l.1 = storeClass odd bp'

/-- The direction permutation of the side-`i` CBP rendering frame. -/
def framePerm (i : Fin 4) : Direction 3 ≃ Direction 3 :=
  Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex i).val)

end Tile.Construction.Take.LastClosed


