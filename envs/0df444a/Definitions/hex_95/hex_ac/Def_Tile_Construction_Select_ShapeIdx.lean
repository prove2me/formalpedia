-- Prove2me | Definitions.hex_95.hex_ac.Def_Tile_Construction_Select_ShapeIdx
-- name    : Tile_Construction_Select_ShapeIdx
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T10:22:55.78801+00:00
-- url     : https://prove2.me/theorems/95ac674a-5b15-5f19-9448-89a2bee6ef28
-- title:
--   Tile.Construction.Select.ShapeIdx
-- statement:
--   Path-order facts of the even SELECT shapes, and their Prop forms (chunk (c), part 3).
--
--   Definition layer of module `Tile.Construction.Select.ShapeIdx` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/ShapeIdx.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_06.hex_77.Def_Tile_Construction_Select_ShapeFacts_grp

set_option autoImplicit false

namespace Tile.Construction.Select.ShapeIdx

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select (Row Label Kind Slot Sel Data PTile pos xm xp ym yp zm zp)

open Tile.Construction.Select.Fibres (canon)

open Tile.Construction.Select.BondGraph (shapeLen dirs)

open Tile.Construction.Select.ShapeFacts (shapes boundary after cls recvOK recvAll launchAll commitAll)

/-- The index check of one glued face `(A, j, y, f)`: every receiver `z` (index `j'` of shape
`B`) is either the next slot of its own shape after `y`'s cell (and then, if the facing value list
is `[t]`, it carries no `s`), or `y`'s own predecessor cell. -/
def idxOK (D : Data) (A : Bool × Bool) (j : ℕ) (y : Slot) (f : Direction 3) (c : ℕ) : Bool :=
  shapes.all fun bb => (D.slots bb.1 bb.2).zipIdx.all fun zj =>
    if cls zj.1.2.1 f.opposite = some (canon c) then
      (decide (1 ≤ zj.2) &&
          (((D.slots bb.1 bb.2)[zj.2 - 1]?).map Prod.fst == some y.1) &&
          ((y.2.1.face f).map Prod.snd != some [Sel.t] || !(zj.1.2.1.sels.elem Sel.s))) ||
        (decide (1 ≤ j) && (((D.slots A.1 A.2)[j - 1]?).map Prod.fst == some zj.1.1))
    else true

def idxAll (D : Data) : Bool :=
  shapes.all fun bb => (D.slots bb.1 bb.2).zipIdx.all fun yj => dirs.all fun f =>
    match yj.1.2.1.face f with
    | some (c, _) => boundary bb.1 yj.2 f || idxOK D bb yj.2 yj.1 f c
    | none => true

end Tile.Construction.Select.ShapeIdx


