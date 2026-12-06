-- Prove2me | Definitions.hex_c6.hex_7c.Def_Tile_Construction_Prefix_Backwrite
-- name    : Tile_Construction_Prefix_Backwrite
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:29:23.753119+00:00
-- url     : https://prove2.me/theorems/c67c166c-50e1-4209-89ae-10ffc2843ec4
-- title:
--   Tile.Construction.Prefix.Backwrite
-- statement:
--   Pinned odd Q6SER trigger BACKWRITE route.
--
--   Definition layer of module `Tile.Construction.Prefix.Backwrite` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/Backwrite.lean

import Definitions.hex_8d.hex_a1.Def_Tile_Construction_Prefix_ProbeGuide_grp
import Definitions.hex_f9.hex_c4.Def_Tile_Geometry_Segments
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Prefix.Backwrite

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (polyline)

def waypoints : List Pt :=
  [(7,1,0), (7,1,-15), (-98,1,-15), (-98,18,-15), (-96,18,-15), (-96,17,-15),
   (-94,17,-15), (-94,17,-14), (-64,17,-14), (-64,19,-14), (-53,19,-14), (-53,19,-13),
   (-51,19,-13), (-51,18,-13), (-51,18,-14), (-39,18,-14), (-39,17,-14), (-32,17,-14),
   (-32,19,-14), (-21,19,-14), (-21,19,-13), (-19,19,-13), (-19,18,-13), (-19,18,-14),
   (-7,18,-14), (-7,17,-14), (0,17,-14), (0,18,-14), (0,18,-15), (2,18,-15),
   (2,19,-15), (2,19,-14), (0,19,-14), (0,20,-14), (-5,20,-14), (-5,20,-13),
   (-7,20,-13), (-7,20,-14), (-19,20,-14), (-19,20,-13), (-21,20,-13), (-21,20,-14),
   (-37,20,-14), (-37,20,-13), (-39,20,-13), (-39,20,-14), (-51,20,-14), (-51,20,-13),
   (-53,20,-13), (-53,20,-14), (-69,20,-14), (-69,20,-13), (-71,20,-13), (-71,20,-14),
   (-83,20,-14), (-83,20,-13), (-85,20,-13), (-85,20,-14), (-94,20,-14), (-94,20,-15),
   (-97,20,-15), (-97,20,-14), (-97,25,-14), (-97,25,-10), (-97,24,-10), (-97,24,-13),
   (-97,19,-13), (-97,19,-16), (-97,18,-16), (-67,18,-16), (-67,17,-16), (-35,17,-16),
   (-35,18,-16), (-35,18,-18), (-3,18,-18), (-3,18,-16), (-3,1,-16), (8,1,-16),
   (8,1,-1)]

def part (lo hi : Nat) : List Pt :=
  (polyline ((waypoints.drop lo).take (hi - lo + 1))).drop 1

def part0 : List Pt := part 0 1

def part1 : List Pt := part 1 2

def part2 : List Pt := part 2 14

def part3 : List Pt := part 14 37

def part4 : List Pt := part 37 53

def part5 : List Pt := part 53 68

def part6 : List Pt := part 68 73

def part7 : List Pt := part 73 78

/-- The number of cells of the half-open axis segment from `a` to `b`. -/
def segLen (a b : Pt) : Nat :=
  if b.1 - a.1 != 0 then (b.1 - a.1).natAbs
  else if b.2.1 - a.2.1 != 0 then (b.2.1 - a.2.1).natAbs
  else (b.2.2 - a.2.2).natAbs

theorem axisSegment_length (a b : Pt) :
    (Tile.Construction.Prefix.Guide.axisSegment a b).length = segLen a b := by
  unfold Tile.Construction.Prefix.Guide.axisSegment segLen
  dsimp only
  split_ifs <;> simp only [List.length_map, List.length_range]

/-- The number of cells of the half-open segments between consecutive waypoints. -/
def segLenSum (ps : List Pt) : Nat :=
  ((ps.zip ps.tail).map fun ab => segLen ab.1 ab.2).sum

theorem segLenSum_cons_cons (a b : Pt) (rest : List Pt) :
    segLenSum (a :: b :: rest) = segLen a b + segLenSum (b :: rest) := by
  simp only [segLenSum, List.tail_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]

/-- A polyline after its first waypoint has as many cells as its segments together. -/
theorem polyline_drop_length : ∀ ps : List Pt, ((polyline ps).drop 1).length = segLenSum ps
  | [] => by simp [polyline, segLenSum]
  | [a] => by simp [polyline, segLenSum]
  | a :: b :: rest => by
      rw [segLenSum_cons_cons, ← polyline_drop_length (b :: rest), ← axisSegment_length]
      simp only [polyline, List.cons_append, List.drop_one, List.tail_cons, List.length_append]

/-- The three cells of column residue `31` at height `19`, depth `-14` west of the station
and east of `x = -97`: no BACKWRITE cell is there. -/
def offCells : List Pt := [(-65, 19, -14), (-33, 19, -14), (-1, 19, -14)]

/-- The closed box from `f` to `b` does not contain `c`. -/
def boxOff (f b c : Pt) : Bool :=
  !(decide (min f.1 b.1 ≤ c.1 ∧ c.1 ≤ max f.1 b.1 ∧ min f.2.1 b.2.1 ≤ c.2.1 ∧
    c.2.1 ≤ max f.2.1 b.2.1 ∧ min f.2.2 b.2.2 ≤ c.2.2 ∧ c.2.2 ≤ max f.2.2 b.2.2))

/-- The bounds of the cells of one segment, from its first step to its end point:
negative `z`, `-98 ≤ x ≤ 8`, `y ≤ 25`, none of the `offCells`, either `z ≤ -3` or
`y ≤ 12` (the detour is at depth `z ≤ -3` wherever it rises above the row `y = 12`), and
`y ≥ 1`. -/
def segBounds (ab : Pt × Pt) : Bool :=
  let f := Tile.Geometry.Segments.firstStep ab.1 ab.2
  decide (max f.2.2 ab.2.2.2 < 0) && decide (max f.1 ab.2.1 ≤ 8) &&
    decide (max f.2.1 ab.2.2.1 ≤ 25) && decide (-98 ≤ min f.1 ab.2.1) &&
    offCells.all (boxOff f ab.2) &&
    decide ((max f.2.2 ab.2.2.2 ≤ -3 ∨ max f.2.1 ab.2.2.1 ≤ 12) ∧ 1 ≤ min f.2.1 ab.2.2.1)

/-- The eight pieces `part lo hi` and their cell counts. -/
def pieceCounts : List (Nat × Nat × Nat) :=
  [(0, 1, 15), (1, 2, 105), (2, 14, 71), (14, 37, 76), (37, 53, 72), (53, 68, 52),
    (68, 73, 66), (73, 78, 77)]

/-- Segment bounds and piece cell counts of the source waypoints. -/
def profile : Bool :=
  (waypoints.zip waypoints.tail).all segBounds &&
    pieceCounts.all fun t => segLenSum ((waypoints.drop t.1).take (t.2.1 - t.1 + 1)) == t.2.2

/-- **The one check on the 79 source waypoints.** -/
theorem profile_ok : profile = true := by decide +kernel

/-- The cell count of a piece, from its segment lengths. -/
theorem part_length {lo hi n : Nat} (ht : (lo, hi, n) ∈ pieceCounts) :
    (part lo hi).length = n := by
  have h0 := profile_ok
  simp only [profile, Bool.and_eq_true, List.all_eq_true] at h0
  have hc := h0.2 _ ht
  simp only [beq_iff_eq] at hc
  rw [part, polyline_drop_length]
  exact hc

theorem part0_length : part0.length = 15 := part_length (by simp [pieceCounts])

theorem part1_length : part1.length = 105 := part_length (by simp [pieceCounts])

theorem part2_length : part2.length = 71 := part_length (by simp [pieceCounts])

theorem part3_length : part3.length = 76 := part_length (by simp [pieceCounts])

theorem part4_length : part4.length = 72 := part_length (by simp [pieceCounts])

theorem part5_length : part5.length = 52 := part_length (by simp [pieceCounts])

theorem part6_length : part6.length = 66 := part_length (by simp [pieceCounts])

theorem part7_length : part7.length = 77 := part_length (by simp [pieceCounts])

def backwritePoints : List Pt :=
  part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7

theorem backwrite_length : backwritePoints.length = 534 := by
  simp [backwritePoints, part0_length, part1_length, part2_length,
    part3_length, part4_length, part5_length, part6_length, part7_length]

def backwritePoint (i : Fin 534) : Pt :=
  backwritePoints[i.val]'(by simpa [backwrite_length] using i.isLt)

def predecessor (i : Fin 534) : Pt :=
  if i.val = 0 then (7,1,0)
  else backwritePoint ⟨i.val - 1, by omega⟩

def successor (i : Fin 534) : Pt :=
  if h : i.val + 1 < 534 then backwritePoint ⟨i.val + 1,h⟩
  else (8,1,0)

def incoming (i : Fin 534) : Label :=
  if i.val = 0 then .backwriteIn
  else .backwriteEdge ⟨i.val - 1, by omega⟩

def outgoing (i : Fin 534) : Label :=
  if h : i.val + 1 < 534 then .backwriteEdge ⟨i.val, by omega⟩
  else .backwriteResume

def backwriteTile (i : Fin 534) : PhysicalTile 3 Label := fun e =>
  if e = toward (backwritePoint i) (predecessor i) then some (incoming i)
  else if e = toward (backwritePoint i) (successor i) then some (outgoing i)
  else none

def backwritePiece : List (Position 3 × PhysicalTile 3 Label) :=
  (List.finRange 534).map fun i =>
    let q := backwritePoint i
    (pos q.1 q.2.1 q.2.2, backwriteTile i)

end Tile.Construction.Prefix.Backwrite


