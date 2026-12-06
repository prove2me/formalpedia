-- Prove2me | Definitions.hex_3c.hex_ca.Def_Tile_Construction_Prefix_ProbeTailRouteProbeGeomCore
-- name    : Tile_Construction_Prefix_ProbeTailRouteProbeGeomCore
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-24T14:31:16.245858+00:00
-- url     : https://prove2.me/theorems/3cca58b2-f355-49ed-8295-3b78c5cea8c2
-- title:
--   Tile.Construction.Prefix.ProbeTailRouteProbeGeom core
-- statement:
--   Defines the return path points, directions, and crossings and the guide directions of the PROBE station.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ProbeTailRouteProbeGeom.lean

import Definitions.hex_24.hex_44.Def_Tile_Construction_Prefix_ProbeStationShift

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailRouteProbeGeom

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.ProbeNativeReturn (Pt toward returnPoints returnPoint predecessor successor)

open Tile.Construction.Prefix.ProbeStore (sourceStoreY)

open Tile.Construction.Prefix.ProbeStationShift (northShift crossesDown crossesIn)

open Tile.Construction.Prefix.ProbeGuide (guidePoints thisPoint prevPoint nextPoint sourcePoint)

/-- Length of the return path. -/
def rlen (p w : Bool) : ℕ := (returnPoints p w).length

/-- Return point `i`. -/
def rpt (p w : Bool) (i : ℕ) : Pt := (returnPoints p w).getD i (0, 0, 0)

/-- The point before return point `i` (the terminal's last cell at `i = 0`). -/
def rprev (p w : Bool) (i : ℕ) : Pt :=
  if i = 0 then (2, sourceStoreY w, 0) else rpt p w (i - 1)

/-- The point after return point `i` (the LO tail after the last one). -/
def rnext (p w : Bool) (i : ℕ) : Pt :=
  if i + 1 < rlen p w then rpt p w (i + 1) else if p then (7, 1, 0) else (5, 1, 0)

/-- Input face of return tile `i`. -/
def rin (p w : Bool) (i : ℕ) : Direction 3 := toward (rpt p w i) (rprev p w i)

/-- Output face of return tile `i`. -/
def rout (p w : Bool) (i : ℕ) : Direction 3 := toward (rpt p w i) (rnext p w i)

/-- The index of the return tile that crosses down into the shifted region's boundary. -/
def cDown (p w : Bool) : ℕ := if p then (if w then 11 else 7) else (if w then 7 else 3)

theorem rpt_eq (p w : Bool) (i : Fin (returnPoints p w).length) :
    returnPoint p w i = rpt p w i.val := by
  unfold returnPoint rpt
  rw [List.getD_eq_getElem]

theorem rprev_eq (p w : Bool) (i : Fin (returnPoints p w).length) :
    predecessor p w i = rprev p w i.val := by
  unfold predecessor rprev
  split_ifs <;> first | rfl | (rw [rpt_eq])

theorem rnext_eq (p w : Bool) (i : Fin (returnPoints p w).length) :
    successor p w i = rnext p w i.val := by
  unfold successor rnext rlen
  split_ifs with h <;> first | rfl | (rw [rpt_eq])

theorem rlen_val (p w : Bool) : rlen p w =
    if p then (if w then 31 else 29) else (if w then 27 else 25) := by
  cases p <;> cases w <;> decide

theorem cDown_lt (p w : Bool) : cDown p w + 2 < rlen p w := by
  rw [rlen_val]; cases p <;> cases w <;> decide

/-- **Return tiles have distinct input and output faces.** -/
theorem ret_in_ne_out (p w : Bool) : ∀ i, i < rlen p w → rin p w i ≠ rout p w i := by
  cases p <;> cases w <;> decide

theorem rout_cDown (p w : Bool) : rout p w (cDown p w) = ym := by
  cases p <;> cases w <;> decide

theorem rin_cIn (p w : Bool) : rin p w (cDown p w + 1) = yp := by
  cases p <;> cases w <;> decide

theorem crossesDown_nat (p w : Bool) : ∀ i, i < rlen p w →
    decide ((rpt p w i).2.1 = sourceStoreY w ∧ (rnext p w i).2.1 = sourceStoreY w - 1) =
      decide (i = cDown p w) := by
  cases p <;> cases w <;> decide

theorem crossesIn_nat (p w : Bool) : ∀ i, i < rlen p w →
    decide ((rpt p w i).2.1 = sourceStoreY w - 1 ∧ (rprev p w i).2.1 = sourceStoreY w) =
      decide (i = cDown p w + 1) := by
  cases p <;> cases w <;> decide

/-- `crossesDown` holds exactly at `cDown`. -/
theorem crossesDown_iff (p w : Bool) (i : Fin (returnPoints p w).length) :
    crossesDown p w i = decide (i.val = cDown p w) := by
  simp only [crossesDown, rpt_eq, rnext_eq]
  exact crossesDown_nat p w i.val i.isLt

/-- `crossesIn` holds exactly at `cDown + 1`. -/
theorem crossesIn_iff (p w : Bool) (i : Fin (returnPoints p w).length) :
    crossesIn p w i = decide (i.val = cDown p w + 1) := by
  simp only [crossesIn, rpt_eq, rprev_eq]
  exact crossesIn_nat p w i.val i.isLt

/-- The north17 shift of a source point. -/
def shPt (y : ℤ) (a : Pt) : Pt := (a.1, a.2.1 + if y ≤ a.2.1 then 1 else 0, a.2.2)

/-- The returning bridge cell. -/
def bridgeCell (p w : Bool) : Position 3 := pos (if p then 5 else 3) (sourceStoreY w) 3

/-- Input face of guide tile `i`. -/
def gin (i : Fin 63) : Direction 3 := toward (thisPoint i) (prevPoint i)

/-- Output face of guide tile `i`. -/
def gout (i : Fin 63) : Direction 3 := toward (thisPoint i) (nextPoint i)

end Tile.Construction.Prefix.ProbeTailRouteProbeGeom


