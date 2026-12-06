-- Prove2me | Definitions.hex_c7.hex_d8.Def_Tile_Construction_Passes_Fup_Links
-- name    : Tile_Construction_Passes_Fup_Links
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T03:21:03.40118+00:00
-- url     : https://prove2.me/theorems/c7d89f25-24a8-5967-ab18-493a86740252
-- title:
--   Tile.Construction.Passes.Fup.Links
-- statement:
--   Positive links of the FUP part of a dispatch trunk.
--
--   Definition layer of module `Tile.Construction.Passes.Fup.Links` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fup/Links.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_c7.hex_f8.Def_Tile_Construction_Passes_Delay_StationParents_grp

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Links

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin columnOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fupTile fupMoves)

open Tile.Construction.Passes.Fup.PieceGenerated (Entry Cell cellPos decodeEntry inventoryTileAt rawRouteCheck)

/-- A positioned raw FUP tile. -/
abbrev RawMove := Position 3 × Tile.Construction.Passes.Fup.PieceGenerated.PhysicalTile

/-- A raw face match: `a` lies on face `e` of `b`, the two facing faces carry one label. -/
def RLink (a b : RawMove) : Prop :=
  ∃ e : Direction 3, Position.translate e.step b.1 = a.1 ∧
    ∃ l, b.2 e = some l ∧ a.2 e.opposite = some l

/-- A numeric entry decoded and translated by `v`. -/
def rawAt (v : Position 3) (e : Entry) : RawMove :=
  (Position.translate v (cellPos e.cell), inventoryTileAt e.row)

/-- A raw chain starting at `x`. -/
def RCh : RawMove → List RawMove → Prop
  | _, [] => True
  | x, y :: l => RLink x y ∧ RCh y l

/-- A raw FUP move placed by a native frame, spelled for side `side`. -/
def phi (side : Fin 4) (f : NativeFrame) (m : RawMove) : Move :=
  (f.place m.1, fupTile side m.2)

/-- A chain of positive links starting at `x`. -/
def Ch : Move → List Move → Prop
  | _, [] => True
  | x, y :: l => SLink x y ∧ Ch y l

/-- `l` followed by `y` is a serial chain (`y` is the exit of `l`). -/
def PathTo : List Move → Move → Prop
  | [], _ => True
  | x :: t, y => Ch x (t ++ [y])

/-- The placed moves of a source piece. -/
def placed (P : SourcePiece) : List Move := P.moves.map fun m => (P.frame.place m.1, m.2)

section Root

variable (root : Root)

/-- The station row of a pass: columns `0, …, L-1` end at the reset head of the prefix. -/
def stations (pass : Fin 9) : List Move :=
  (List.finRange (root.fupWord pass).bits.length).flatMap fun c => placed (.fupStation root pass c)

/-- The return segments of a pass, east (`0`) to west (`L-1`), end at the head's first tile. -/
def segments (pass : Fin 9) : List Move :=
  (List.finRange (root.fupWord pass).bits.length).flatMap fun s => placed (.fupSegment root pass s)

/-- **The FUP moves of one pass, in source order**: station columns `0..L-1`, prefix,
segments `0..L-1`, head. -/
def fupPass (pass : Fin 9) : List Move :=
  stations root pass ++ placed (.fupPrefix root pass) ++ segments root pass ++
    placed (.fupHead root pass)

/-- `a` is the last tile of `l`, `b` the first tile of `m`, and `a` links to `b`. -/
def Seam (l m : List Move) : Prop :=
  ∀ a b, l.getLast? = some a → m.head? = some b → SLink a b

end Root

end Tile.Construction.Passes.Fup.Links


