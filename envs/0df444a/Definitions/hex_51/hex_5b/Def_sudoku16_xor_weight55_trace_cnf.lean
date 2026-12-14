-- Prove2me | Definitions.hex_51.hex_5b.Def_sudoku16_xor_weight55_trace_cnf
-- name    : sudoku16_xor_weight55_trace_cnf
-- status  : Definition
-- author  : @Brian Carpenter
-- created : 2026-12-14T20:36:52.337853+00:00
-- url     : https://prove2.me/theorems/515b6136-27ab-5f19-8538-ebaf85f41dbc
-- title:
--   The 256-variable clause formula for the weight-55 two-cell traces
-- statement:
--   A concrete Boolean formula for weight 55. The positive clauses cover translated short changes whose trace has at most two positions on one XOR diagonal. The negative clauses enforce panel capacities and exclude triples and quadruples which cannot extend to a legal five-cell panel. Anchor substitution and signed-literal sorting fix the order used by the external LRAT certificate. The zero-based variables in the Lean CNF correspond to DIMACS variables 1 through 256.
-- source:
--   Weight-55 diagonal trace bound, https://prove2.me/theorems/47667158-e240-507f-af08-2a0dc800e2ba

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Std.Sat.CNF

open Xor84PublicCases.Sudoku81 Xor84PublicCases.Xor84Incidence Xor84PublicCases.Xor84ShortPanel
namespace Weight55CNF

def heavy : Pair := (1, 1)
def anchor : Pair := (0, 2)
def outer (p : Cell) : Pair := (p.1, p.2.2.2)
def inner (p : Cell) : Pair := (p.2.1, p.2.2.1)
def diagonal (j : Pair) : Q := xor4 j.1 j.2
def cap (k : Pair) := if k = heavy then 8 else if k = (0, 0) then 6 else 5
def pairs : List Pair := (List.finRange 4).flatMap fun a => (List.finRange 4).map (a, ·)
def cells : List Cell := pairs.flatMap fun k => pairs.map (slot true k)
def support (m : Nat) (t : Cell) : Finset Cell :=
  Finset.univ.filter fun p => m.testBit (idx (shift p t)) = true
def trace (m : Nat) (t : Cell) : Finset Pair :=
  Finset.univ.filter fun j => m.testBit (idx (shift (slot true heavy j) t)) = true
def retained (m : Nat) (t : Cell) : Bool :=
  let u := trace m t
  decide (u.card ≤ 2 ∧ ∃ d : Q, ∀ j ∈ u, diagonal j = d)

def edges : List (Finset Cell) :=
  (shortMasks.flatMap fun m => (cells.filter (retained m)).map (support m)).dedup

def subsets (n : Nat) : List (Finset Pair) := (pairs.sublistsLen n).map List.toFinset
def liftPanel (k : Pair) (u : Finset Pair) : Finset Cell := u.image (slot true k)

def internalEdges (es : List (Finset Cell)) (k : Pair) : List (Finset Pair) :=
  (es.filter fun e => decide (∀ p ∈ e, outer p = k)).map fun e => e.image inner

def legalFive (localEdges : List (Finset Pair)) : List (Finset Pair) :=
  (subsets 5).filter fun u => localEdges.all fun e => decide (∃ j ∈ e, j ∈ u)

-- Only minimal incompatible triples and quadruples occur in this instance.
def boundary (localEdges : List (Finset Pair)) : List (Finset Pair) :=
  let shapes := legalFive localEdges
  let hasExtension := fun (u : Finset Pair) => shapes.any fun y => decide (u ⊆ y)
  (subsets 3 ++ subsets 4).filter fun u =>
    !hasExtension u && decide (∀ j ∈ u, hasExtension (u.erase j) = true)

abbrev Raw := Bool × Finset Cell

def clauses (es : List (Finset Cell)) : List Raw :=
  es.map (true, ·) ++ (pairs.filter (· != anchor)).flatMap fun k =>
    let excess := subsets (cap k + 1)
    let invalid := if k = (0, 0) ∨ k = heavy then [] else boundary (internalEdges es k)
    (excess ++ invalid).map fun u => (false, liftPanel k u)

def dimacsLit (polarity : Bool) (p : Cell) : Int :=
  let n : Int := idx p + 1
  if polarity then n else -n

def pack (r : Raw) : Option (List Int) :=
  if ∃ p ∈ r.2, outer p = anchor ∧ canonical.testBit (pairIndex (inner p)) = r.1 then none
  else some (((r.2.filter fun p => outer p ≠ anchor).image (dimacsLit r.1)).sort (· ≤ ·))

def unique : List (List Int) → List (List Int)
  | [] => []
  | x :: xs => if xs.head? = some x then unique xs else x :: unique xs

def dimacs : List (List Int) := unique (((clauses edges).filterMap pack).mergeSort
  fun x y => decide (x.length < y.length ∨ (x.length = y.length ∧ x ≤ y)))

def literal (i : Int) : Nat × Bool := (i.natAbs - 1, decide (0 < i))
def formula : Std.Sat.CNF Nat := ⟨(dimacs.map (List.map literal)).toArray⟩

end Weight55CNF


