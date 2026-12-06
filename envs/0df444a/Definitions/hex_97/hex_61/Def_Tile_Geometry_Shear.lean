-- Prove2me | Definitions.hex_97.hex_61.Def_Tile_Geometry_Shear
-- name    : Tile_Geometry_Shear
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:28:34.027112+00:00
-- url     : https://prove2.me/theorems/97610dec-d41e-4a1f-80ea-1fecfd2cc4d6
-- title:
--   Tile.Geometry.Shear
-- statement:
--   The `+7` shear of a cell path above the cut `y = 13`.
--
--   Definition layer of module `Tile.Geometry.Shear` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Geometry/Shear.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_f9.hex_c4.Def_Tile_Geometry_Segments
import Mathlib.Tactic

set_option autoImplicit false

namespace Tile.Geometry.Shear

open Tile.Geometry.Segments

/-- The shift of one cell: `+7` in `z` at `y ≥ 13`. -/
def shP (q : Pt) : Pt := (q.1, q.2.1, q.2.2 + if 13 ≤ q.2.1 then 7 else 0)

/-- `a → b` crosses the cut upwards. -/
def crossUp (a b : Pt) : Bool := decide (a.2.1 < 13 ∧ 13 ≤ b.2.1)

/-- `a → b` crosses the cut downwards. -/
def crossDown (a b : Pt) : Bool := decide (13 ≤ a.2.1 ∧ b.2.1 < 13)

/-- The bridge between the shifted cells `a` and `b`: seven cells at `b`'s `x, y`, from `a`'s
`z` up (`up`) or down. -/
def bridge (a b : Pt) (up : Bool) : List Pt :=
  (List.finRange 7).map fun k => (b.1, b.2.1, a.2.2 + if up then (k.val : Int) else -(k.val : Int))

/-- The shear after the cell `prev` (already shifted to `sprev`). -/
def shearGo (prev sprev : Pt) : List Pt → List Pt
  | [] => [sprev]
  | cur :: rest =>
      if crossUp prev cur then
        sprev :: bridge sprev (shP cur) true ++ shearGo cur (shP cur) rest
      else if crossDown prev cur then
        sprev :: bridge sprev (shP cur) false ++ shearGo cur (shP cur) rest
      else
        sprev :: shearGo cur (shP cur) rest

/-- **The shear of a cell path.** -/
def shear : List Pt → List Pt
  | [] => []
  | a :: rest => shearGo a (shP a) rest

/-- A step of the path that crosses the cut is a unit `y`-step. -/
def Step (a b : Pt) : Prop :=
  (crossUp a b = true → a.1 = b.1 ∧ a.2.2 = b.2.2 ∧ b.2.1 = 13) ∧
  (crossDown a b = true → a.1 = b.1 ∧ a.2.2 = b.2.2 ∧ b.2.1 = 12)

instance (a b : Pt) : Decidable (Step a b) := by
  unfold Step
  infer_instance

/-- The part of the box `bx` below the cut. -/
def lowB (bx : Pt × Pt) : List (Pt × Pt) :=
  if min bx.1.2.1 bx.2.2.1 ≤ 12 then
    [((min bx.1.1 bx.2.1, min bx.1.2.1 bx.2.2.1, min bx.1.2.2 bx.2.2.2),
      (max bx.1.1 bx.2.1, min (max bx.1.2.1 bx.2.2.1) 12, max bx.1.2.2 bx.2.2.2))]
  else []

/-- The part of the box `bx` above the cut, moved by `+7` in `z`. -/
def upB (bx : Pt × Pt) : List (Pt × Pt) :=
  if 13 ≤ max bx.1.2.1 bx.2.2.1 then
    [((min bx.1.1 bx.2.1, max (min bx.1.2.1 bx.2.2.1) 13, min bx.1.2.2 bx.2.2.2 + 7),
      (max bx.1.1 bx.2.1, max bx.1.2.1 bx.2.2.1, max bx.1.2.2 bx.2.2.2 + 7))]
  else []

/-- The bridge region of the box `bx`: its rows `y = 12, 13`, `z` extended by `7`. -/
def brB (bx : Pt × Pt) : List (Pt × Pt) :=
  if min bx.1.2.1 bx.2.2.1 ≤ 13 ∧ 12 ≤ max bx.1.2.1 bx.2.2.1 then
    [((min bx.1.1 bx.2.1, max (min bx.1.2.1 bx.2.2.1) 12, min bx.1.2.2 bx.2.2.2),
      (max bx.1.1 bx.2.1, min (max bx.1.2.1 bx.2.2.1) 13, max bx.1.2.2 bx.2.2.2 + 7))]
  else []

/-- **The boxes of the sheared boxes `S`.** -/
def shearBoxes (S : List (Pt × Pt)) : List (Pt × Pt) :=
  S.flatMap fun bx => lowB bx ++ upB bx ++ brB bx

/-- The step `a → b` stays on one side of the cut, or is a unit `y`-step. -/
def CutAdj (a b : Pt) : Prop :=
  (13 ≤ a.2.1 ↔ 13 ≤ b.2.1) ∨
    (a.1 = b.1 ∧ a.2.2 = b.2.2 ∧ (a.2.1 + 1 = b.2.1 ∨ b.2.1 + 1 = a.2.1))

/-- The north shift of a cell: `+1` in `y` at `y ≥ Y`. -/
def nsP (Y : ℤ) (q : Pt) : Pt := (q.1, q.2.1 + (if Y ≤ q.2.1 then 1 else 0), q.2.2)

/-- The north shift of a box: rows at `y ≥ Y` move by one. -/
def nsB (Y : ℤ) (bx : Pt × Pt) : Pt × Pt :=
  ((min bx.1.1 bx.2.1, min bx.1.2.1 bx.2.2.1 + (if Y ≤ min bx.1.2.1 bx.2.2.1 then 1 else 0),
    min bx.1.2.2 bx.2.2.2),
   (max bx.1.1 bx.2.1, max bx.1.2.1 bx.2.2.1 + (if Y ≤ max bx.1.2.1 bx.2.2.1 then 1 else 0),
    max bx.1.2.2 bx.2.2.2))

/-- The box of an upward run of `n` cells from `(x, y0, z)`. -/
def upBox (x y0 z : ℤ) (n : ℕ) : Pt × Pt := ((x, y0, z), (x, y0 + (n : ℤ) - 1, z))

/-- The box of a downward run of `n` cells from `(x, y0, z)`. -/
def downBox (x y0 z : ℤ) (n : ℕ) : Pt × Pt := ((x, y0 - (n : ℤ) + 1, z), (x, y0, z))

end Tile.Geometry.Shear


