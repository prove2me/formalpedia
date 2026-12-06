-- Prove2me | Definitions.hex_b4.hex_98.Def_Tile_Construction_Intake_DispEnvTail
-- name    : Tile_Construction_Intake_DispEnvTail
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T04:58:41.138074+00:00
-- url     : https://prove2.me/theorems/b4983aad-92e5-5c49-ad71-5e518c3400fd
-- title:
--   Tile.Construction.Intake.DispEnvTail
-- statement:
--   The dispatch envelope, tail part: FUP and FAN.
--
--   Definition layer of module `Tile.Construction.Intake.DispEnvTail` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/DispEnvTail.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_97.hex_61.Def_Tile_Geometry_Shear
import Definitions.hex_bb.hex_d5.Def_Tile_Construction_Passes_Fan_ForkSiteNative
import Definitions.hex_c9.hex_1e.Def_Tile_Construction_Passes_Fan_Driver

set_option autoImplicit false

set_option linter.unusedVariables false

namespace Tile.Construction.Intake.DispEnvTail

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Chain.RetentionHome (place vec Lz hz)

open Tile.Construction.Model.Scale (Pt rot)

open Tile.ATAM.R5Service (Macro)

open Tile.Construction.Passes.Fan.StructuralGuide (axisSegment polyline)

section Literal

open Tile.Construction.Passes.Fan.Driver in
/-- The station check of one template (the box and the low-face fact), as a Boolean. -/
def stationOK (p : Bool) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool) : Bool :=
  ((fanDriver p).template s b).all fun q =>
    decide ((-1 ≤ q.1 1 ∧ q.1 1 ≤ 22 ∧ -44 ≤ q.1 2 ∧ q.1 2 ≤ 7) ∧
        (q.1 0 = -1 → q.1 2 ≤ 0 → q.1 1 = -1 ∨ q.1 1 = 3))

section FanPos

open Tile.Checker.TreeStock (pos)

/-- The reader positions. -/
def readerPosL (b : Bool) : List (Position 3) :=
  ([.lu, .ln, .pb, .bl, .en, .branch, .branchBack, .branchLow] :
      List Tile.Construction.Passes.Fan.StructuralReader.Role).map
    (Tile.Construction.Passes.Fan.StructuralReader.readerPos b)

/-- The raw store positions, from the read bit `b` and the output `o`. -/
def rawStorePos (p b : Bool) (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    List (Position 3) :=
  let ys := Tile.Construction.Passes.Fan.StructuralStore.sourceStartY b
  let x := Tile.Construction.Passes.Fan.StructuralStore.storeX p
  let y := Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY o.1
  ([pos 0 ys 0] ++ (if p then [pos (-1) ys 0] else []) ++ [pos x ys 1, pos x ys 2]) ++
    (List.finRange (Tile.Construction.Passes.Fan.StructuralStore.northRunCount b o.1)).map
      (fun i => pos x (ys + 1 + (i.val : ℤ)) 2) ++
    (if p then [pos (-1) y 2, pos (-1) y 1, pos 0 y 1, pos 1 y 1, pos 2 y 1, pos 2 y 0]
      else [pos 0 y 2, pos 1 y 2, pos 2 y 2, pos 2 y 1, pos 2 y 0])

/-- The store positions after the north17 shift, with the store bridge. -/
def nativeStorePos (p b : Bool) (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    List (Position 3) :=
  let y := Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY o.1
  (rawStorePos p b o).flatMap fun q =>
    if q = pos (Tile.Construction.Passes.Fan.StructuralStore.storeX p) y 2 then
      [pos (Tile.Construction.Passes.Fan.StructuralStore.storeX p) y 2,
          Tile.Construction.Passes.Fan.Station.northShift y q]
    else [Tile.Construction.Passes.Fan.Station.northShift y q]

/-- The excursion positions. -/
def excursionPos (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) : List (Position 3) :=
  (List.finRange (Tile.Construction.Passes.Fan.StructuralExcursion.excursionPoints o).length).map
      fun i =>
    let q := Tile.Construction.Passes.Fan.StructuralExcursion.excursionPoint o i
    pos q.1 q.2.1 q.2.2

/-- The return positions after the north17 shift, with the return bridge, then the LO tail. -/
def nativeReturnPos (p : Bool) (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    List (Position 3) :=
  let w := o.1
  let y := Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w
  ((List.finRange (Tile.Construction.Passes.Fan.StructuralReturn.returnPoints p w).length).flatMap
      fun i =>
    let q := Tile.Construction.Passes.Fan.StructuralReturn.returnPoint p w i
    if Tile.Construction.Passes.Fan.Station.crossesDown p w i then
      [Tile.Construction.Passes.Fan.Station.northShift y (pos q.1 q.2.1 q.2.2),
          pos (if p then 5 else 3) y 3]
    else [Tile.Construction.Passes.Fan.Station.northShift y (pos q.1 q.2.1 q.2.2)]) ++
  (if p then [pos 7 1 0] else [pos 5 1 0, pos 6 1 0, pos 7 1 0])

/-- The guide positions. -/
def guidePos : List (Position 3) :=
  (List.finRange 63).map fun i =>
    let q := Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i
    pos q.1 q.2.1 q.2.2

/-- **The positions of a FAN station** of parity `p`, read bit `b` and output `o`. -/
def stationPos (p b : Bool) (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    List (Position 3) :=
  readerPosL b ++ nativeStorePos p b o ++ excursionPos o ++ nativeReturnPos p o ++ guidePos ++
    [pos 31 1 0]

/-- The box and the low-face fact on one position. -/
def posOK (x : Position 3) : Bool :=
  decide ((-1 ≤ x 1 ∧ x 1 ≤ 22 ∧ -44 ≤ x 2 ∧ x 2 ≤ 7) ∧
    (x 0 = -1 → x 2 ≤ 0 → x 1 = -1 ∨ x 1 = 3))

/-- A lattice position as a cell. -/
def ofPos (x : Position 3) : ℤ × ℤ × ℤ := (x 0, x 1, x 2)

/-- Point boxes of a cell list. -/
def pts (L : List (ℤ × ℤ × ℤ)) : List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) := L.map fun q => (q, q)

/-- The store start positions. -/
def startP (p b : Bool) : List (Position 3) :=
  [pos 0 (Tile.Construction.Passes.Fan.StructuralStore.sourceStartY b) 0] ++
    (if p then [pos (-1) (Tile.Construction.Passes.Fan.StructuralStore.sourceStartY b) 0] else
                []) ++
    [pos (Tile.Construction.Passes.Fan.StructuralStore.storeX p)
        (Tile.Construction.Passes.Fan.StructuralStore.sourceStartY b) 1,
     pos (Tile.Construction.Passes.Fan.StructuralStore.storeX p)
         (Tile.Construction.Passes.Fan.StructuralStore.sourceStartY b) 2]

/-- The store column's north run. -/
def runP (p b w : Bool) : List (Position 3) :=
  (List.finRange (Tile.Construction.Passes.Fan.StructuralStore.northRunCount b w)).map fun i =>
    pos (Tile.Construction.Passes.Fan.StructuralStore.storeX p)
        (Tile.Construction.Passes.Fan.StructuralStore.sourceStartY b + 1 + (i.val : ℤ)) 2

/-- The store terminal positions. -/
def termP (p w : Bool) : List (Position 3) :=
  if p then
    [pos (-1) (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w) 2,
        pos (-1) (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w) 1,
     pos 0 (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w) 1,
         pos 1 (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w) 1,
     pos 2 (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w) 1,
         pos 2 (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w) 0]
  else
    [pos 0 (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w) 2,
        pos 1 (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w) 2,
     pos 2 (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w) 2,
         pos 2 (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w) 1,
     pos 2 (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w) 0]

/-- The boxes of the source store cells. -/
def rawStoreB (p b w : Bool) : List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) :=
  pts ((startP p b).map ofPos) ++
    [Shear.upBox (Tile.Construction.Passes.Fan.StructuralStore.storeX p)
        (Tile.Construction.Passes.Fan.StructuralStore.sourceStartY b + 1) 2
      (Tile.Construction.Passes.Fan.StructuralStore.northRunCount b w)] ++
    pts ((termP p w).map ofPos)

/-- The store bridge cell in front of a lifted source cell. -/
def preS (p w : Bool) (q : Position 3) : List (ℤ × ℤ × ℤ) :=
  if q = pos (Tile.Construction.Passes.Fan.StructuralStore.storeX p)
      (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w) 2 then
    [(Tile.Construction.Passes.Fan.StructuralStore.storeX p,
        Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 2)]
  else []

/-- The guide corners (`Tile.Construction.Passes.Fan.StructuralGuide.guidePoints`). -/
def guideCorners : List (ℤ × ℤ × ℤ) :=
  [(7,1,0), (12,1,0), (12,6,0), (12,6,7), (31,6,7),
   (31,9,7), (31,9,6), (31,8,6), (31,7,6), (26,7,6),
   (26,7,0), (26,1,0), (31,1,0)]

/-- The boxes of the source return cells. -/
def rawReturnB (p w : Bool) : List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) :=
  if p then
    pts ([(3, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 0),
        (4, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 0),
        (4, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 1),
            (4, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 2),
        (4, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 3)] ++
        (List.range (19 - Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w).toNat).map
          (fun k : ℕ => ((4 : ℤ), Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w + 1 +
                          (k : ℤ), (3 : ℤ))) ++
        [(5, 19, 3)]) ++
      [Shear.downBox 5 18 3 18] ++ pts [(5, 1, 2), (5, 1, 1), (5, 1, 0), (6, 1, 0)]
  else
    pts ((if w then [(3, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 0),
        (3, 17, 0), (3, 18, 0)]
        else [(3, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 0)]) ++
        [(3, 18, 1), (3, 18, 2), (3, 18, 3)]) ++
      [Shear.downBox 3 17 3 17] ++ pts [(3, 1, 2), (3, 1, 1), (3, 1, 0), (4, 1, 0)]

/-- The return bridge cell after a lifted return cell. -/
def postR (p w : Bool) (i : Fin (Tile.Construction.Passes.Fan.StructuralReturn.returnPoints p
    w).length) :
    List (ℤ × ℤ × ℤ) :=
  if Tile.Construction.Passes.Fan.Station.crossesDown p w i then
    [(if p then 5 else 3, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 3)]
  else []

/-- The LO tail cells. -/
def loC (p : Bool) : List (ℤ × ℤ × ℤ) :=
  if p then [(7, 1, 0)] else [(5, 1, 0), (6, 1, 0), (7, 1, 0)]

/-- **The boxes of the FAN station** of parity `p`, read bit `b` and output `o`. -/
def stBoxes (p b : Bool) (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) :=
  pts ((readerPosL b).map ofPos) ++
    ((rawStoreB p b o.1).map (Shear.nsB (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY
        o.1)) ++
      [((Tile.Construction.Passes.Fan.StructuralStore.storeX p,
          Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY o.1, 2),
        (Tile.Construction.Passes.Fan.StructuralStore.storeX p,
            Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY o.1, 2))]) ++
    Segments.pieceBoxes (Tile.Construction.Passes.Fan.StructuralExcursion.excursionCorners o) ++
    (((rawReturnB p o.1).map (Shear.nsB (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY
        o.1)) ++
      [((if p then 5 else 3, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY o.1, 3),
        (if p then 5 else 3, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY o.1, 3))]) ++
            pts (loC p)) ++
    Segments.pieceBoxes guideCorners ++ pts ([pos 31 1 0].map ofPos)

/-- A box inside the station box, whose part on the low face `x = -1, z ≤ 0` is a single row
`y = -1` or `y = 3`. -/
def fanBox (bx : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) : Bool :=
  decide (-1 ≤ min bx.1.2.1 bx.2.2.1 ∧ max bx.1.2.1 bx.2.2.1 ≤ 22 ∧
    -44 ≤ min bx.1.2.2 bx.2.2.2 ∧ max bx.1.2.2 bx.2.2.2 ≤ 7 ∧
    (min bx.1.1 bx.2.1 ≤ -1 → -1 ≤ max bx.1.1 bx.2.1 → min bx.1.2.2 bx.2.2.2 ≤ 0 →
      (min bx.1.2.1 bx.2.2.1 = -1 ∧ max bx.1.2.1 bx.2.2.1 = -1) ∨
        (min bx.1.2.1 bx.2.2.1 = 3 ∧ max bx.1.2.1 bx.2.2.1 = 3)))

end FanPos

end Literal

section Bases

/-- `ofsAt u l = u + l·(0,17,7)` (coordinates). -/
theorem ofsAt_c (u : Position 3) (l : ℕ) :
    Tile.Construction.Passes.Fup.Stage.ofsAt u l 0 = u 0 ∧
      Tile.Construction.Passes.Fup.Stage.ofsAt u l 1 = u 1 + 17 * (l : ℤ) ∧
      Tile.Construction.Passes.Fup.Stage.ofsAt u l 2 = u 2 + 7 * (l : ℤ) := by
  have h := Tile.Construction.Passes.Fan.ForkSiteNative.ofsAt_coords u l
  refine ⟨?_, ?_, ?_⟩ <;> rw [h] <;>
    simp
        [Tile.Construction.Passes.Fup.Seam.V,
        Tile.Construction.Passes.Fup.PieceGenerated.pos] <;> ring

end Bases

end Tile.Construction.Intake.DispEnvTail


