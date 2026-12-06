-- Prove2me | Definitions.hex_ad.hex_ac.Def_Tile_Geometry_SegmentCorners
-- name    : Tile_Geometry_SegmentCorners
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:28:10.39485+00:00
-- url     : https://prove2.me/theorems/adac13b5-3db1-4aa8-bf95-f541f5c0df65
-- title:
--   Tile.Geometry.SegmentCorners
-- statement:
--   Corners and regions of a polyline.
--
--   Definition layer of module `Tile.Geometry.SegmentCorners` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Geometry/SegmentCorners.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_f9.hex_c4.Def_Tile_Geometry_Segments
import Mathlib.Tactic

set_option autoImplicit false

namespace Tile.Geometry.SegmentCorners

open Tile.Geometry.Segments (Pt axisSegment polyFrom polyline InReg)

/-- Two corners differ in at most one coordinate. -/
def CornerAligned (a b : Pt) : Prop :=
  (a.1 = b.1 ∧ a.2.1 = b.2.1) ∨ (a.1 = b.1 ∧ a.2.2 = b.2.2) ∨ (a.2.1 = b.2.1 ∧ a.2.2 = b.2.2)

/-- Consecutive corners of a corner list are aligned. -/
def CornersAligned : List Pt → Prop
  | a :: b :: rest => CornerAligned a b ∧ CornersAligned (b :: rest)
  | _ => True

/-- Bounds `(x0, x1, y0, y1, z0, z1)` of a region `[x0, x1] × [y0, y1] × [z0, z1]`. -/
abbrev Bounds := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ

/-- `q` lies in the region with bounds `r`. -/
def InBounds (r : Bounds) (q : Pt) : Prop :=
  InReg r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2 q

/-- The corners lie in the regions `rs` by consecutive pairs: each two consecutive corners lie
together in one of the regions (a single corner lies in one of them). -/
def PairsIn (rs : List Bounds) : List Pt → Prop
  | [] => True
  | [a] => ∃ r ∈ rs, InBounds r a
  | a :: b :: rest => (∃ r ∈ rs, InBounds r a ∧ InBounds r b) ∧ PairsIn rs (b :: rest)

end Tile.Geometry.SegmentCorners


