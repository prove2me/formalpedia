-- Prove2me | Definitions.hex_10.hex_87.Def_Tile_Construction_Select_GuideOccupied
-- name    : Tile_Construction_Select_GuideOccupied
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T17:22:13.667913+00:00
-- url     : https://prove2.me/theorems/1087786d-7e15-5a5f-aae3-64109401381b
-- title:
--   Tile.Construction.Select.GuideOccupied
-- statement:
--   The SELECT station guides behind a registered SELECT return are earlier cells.
--
--   Definition layer of module `Tile.Construction.Select.GuideOccupied` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/GuideOccupied.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_eb.hex_a1.Def_Tile_Construction_Tower_PositiveParent_grp

set_option autoImplicit false

namespace Tile.Construction.Select.GuideOccupied

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain

open Tile.Construction.Tower.EntryAncestry

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame WordVersion cbpData cbpStationOrigin EntryRef)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

/-- A registered last-slot SELECT station of column `j` with the given word, side, parity and
frame. -/
def LastReg (T : Tower raw n) (W : WordVersion) (s : Fin 4) (o : Bool) (F : NativeFrame)
    (j : Nat) : Prop :=
  ∃ (R : SelectStationRole) (ch : Option EntryRef),
    Reg T (.selectStation R ch : AuthSource code hcode hseed) ∧
    R.word = W ∧ R.side = s ∧ R.odd = o ∧ R.frame = F ∧ R.column.val = j ∧
    R.slot.val + 1 = ((cbpData R.side R.odd).slots R.trace.row.b R.trace.row.bp).length

end

end Tile.Construction.Select.GuideOccupied


