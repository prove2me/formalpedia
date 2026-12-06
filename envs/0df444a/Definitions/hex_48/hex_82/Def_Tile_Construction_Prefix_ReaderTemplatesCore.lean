-- Prove2me | Definitions.hex_48.hex_82.Def_Tile_Construction_Prefix_ReaderTemplatesCore
-- name    : Tile_Construction_Prefix_ReaderTemplatesCore
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T03:11:07.750842+00:00
-- url     : https://prove2.me/theorems/4882ceea-fec7-4b72-8650-7bee22521ba3
-- title:
--   Tile.Construction.Prefix.ReaderTemplates core
-- statement:
--   Defines the reader station geometries, row references, guard positions, and the order predicate for the Q6SER driver.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ReaderTemplates.lean

import Definitions.hex_36.hex_56.Def_Tile_Construction_Prefix_SourceStateMap
import Definitions.hex_31.hex_dd.Def_Tile_Checker_ReaderStock
import Definitions.hex_a3.hex_cf.Def_Tile_Construction_Passes_Lift_StationGeometry

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

noncomputable section

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.SemanticGeometry (suffix)

/-- The station geometries after the common reader prefix: the source cells of the seven
read/write/tail/trigger cases (`Tile.Construction.Passes.Lift.SemanticGeometry.suffix`). -/
def readerGeometries : Tile.Checker.ReaderStock.GeometryCatalog where
  tail0 := suffix false false false false
  tail1 := suffix true true false false
  tail2 := suffix true false false false
  tail3 := suffix false true false false
  tail4 := suffix false false false true
  tail5 := suffix false false true false
  tail6 := suffix true true true false

/-- The suffix of a geometry after the common reader prefix. -/
def qsuffix : {bit : Bool} → Tile.Checker.ReaderStock.GeometryKind bit → List (Position 3)
  | _, .g0 => readerGeometries.tail0
  | _, .g1 => readerGeometries.tail1
  | _, .g2 => readerGeometries.tail2
  | _, .g3 => readerGeometries.tail3
  | _, .g4 => readerGeometries.tail4
  | _, .g5 => readerGeometries.tail5
  | _, .g6 => readerGeometries.tail6

/-- The geometry of a station reading `b`, writing `c`, of class `k` (0 ordinary,
1 tail, 2 trigger): ordinary stations by their two bits, the trigger station, and
tail stations by their bit. -/
def qkind : (b : Bool) → Bool → Nat → Tile.Checker.ReaderStock.GeometryKind b
  | false, false, 0 => .g0
  | true, true, 0 => .g1
  | true, false, 0 => .g2
  | false, true, 0 => .g3
  | false, _, 2 => .g4
  | false, _, _ => .g5
  | true, _, _ => .g6

/-- The geometry of the station read in state `s` with bit `b`. -/
def qkindOf (s : QState) (b : Bool) : Tile.Checker.ReaderStock.GeometryKind b :=
  qkind b (qdelta s b).1 (qcls s b)

/-- A stock row, named by its ordinal. -/
structure QRowRef where
  ordinal : Nat

/-- One reader occurrence: its row ordinals and its geometry. -/
structure QReader (bit : Bool) where
  entry : QRowRef
  guard : QRowRef
  lu : Nat
  ln : Nat
  pb : Nat
  bl : Nat
  tail : List Nat
  geometry : Tile.Checker.ReaderStock.GeometryKind bit

/-- The row ordinals of an occurrence, in template order. -/
def QReader.indices {bit : Bool} (reader : QReader bit) : List Nat :=
  [reader.lu, reader.ln, reader.pb, reader.bl, reader.entry.ordinal, reader.guard.ordinal] ++
    reader.tail

/-- The distinct station geometries, with the original empty default. -/
def qgeom : Nat → List (Position 3) := readerGeometries.at

/-- The first row of the working reset of a completed row. -/
def qHead : Nat := 106572

/-- The read guard of a station reading `b` (the input bit's blocker). -/
def readGuard (b : Bool) : Position 3 := if b then pos 2 0 0 else pos 2 2 0

/-- Per-entry geometry of a station of class `c`: the cells at `z ≥ 0` lie in
the slab `-1 ≤ x ≤ 31` with the two separation faces of `Tile.Construction.Passes.Driver.Extent`;
the cells below the working row (`z < 0`: double stores, markers, detour)
satisfy `x ≤ 27`, lie at `x ≥ -4` unless the station is the trigger, and
never belong to an ordinary station. -/
def qcellOK (c : Nat) (q : Position 3) : Bool :=
  decide ((0 ≤ q 2 →
      -1 ≤ q 0 ∧ q 0 ≤ 31 ∧
      (q 0 = -1 → q 2 ≤ 2 ∧ q ≠ pos (-1) 1 0) ∧
      (q 0 = 31 → q = pos 31 1 0 ∨ 6 ≤ q 2)) ∧
    (q 2 < 0 → q 0 ≤ 27 ∧ (c ≠ 2 → -4 ≤ q 0) ∧ c ≠ 0))

/-- The cell of the next generation's read guard of bit `c`: where the station
writes `c` into the working row. -/
def nextReadGuard (c : Bool) : Position 3 := if c then pos 2 17 0 else pos 2 19 0

/-- The probe-row cell of bit `c`, 14 below the working row. -/
def probeStore (c : Bool) : Position 3 := if c then pos 2 17 (-14) else pos 2 19 (-14)

/-- The order facts of the driver: `qpost` is closed under steps, a station
entered before the trigger state is reachable only from ordinary stations,
and the trigger station is entered in a state that can reach itself. -/
def qorderOK (s : QState) (b : Bool) : Bool :=
  (!qpost s || qpost (qdelta s b).2) &&
  (qpost (qdelta s b).2 || decide (qcls s b = 0)) &&
  (decide (qcls s b ≠ 2) || !qpost s)

end

end Tile.Construction.Prefix.Q6serGen


