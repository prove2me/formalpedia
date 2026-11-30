-- Prove2me | Definitions.hex_43.hex_47.Def_B66P0304
-- name    : B66P0304
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:31:07.970977+00:00
-- url     : https://prove2.me/theorems/43471fa3-ae19-541f-8afe-1cd8455584b2
-- title:
--   Quotient layers, binary relation masks, and star classification
-- statement:
--   The base is {0,1,2,4,8,15}; its fifteen nonzero differences label its edges. Outside pairs lie in the three fixed translated copies with offsets 16, 32 and 48. Repair means a combination of zero-XOR quadruples having exactly the base as its symmetric difference.
-- source:
--   Formalized research result, inventory entry P03-04.

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

namespace P0304

/-- The prescribed six-point subset of `F₂⁶`, represented by its integer masks. -/
def base : Finset Nat := {0, 1, 2, 4, 8, 15}

def xor4 (a b c d : Nat) : Nat := Nat.xor (Nat.xor a b) (Nat.xor c d)

def zeroRelation (a b c d : Nat) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ xor4 a b c d = 0

def r₁ : Finset Nat := {0, 1, 16, 17}
def r₂ : Finset Nat := {0, 2, 32, 34}
def r₃ : Finset Nat := {0, 15, 52, 59}
def r₄ : Finset Nat := {4, 16, 32, 52}
def r₅ : Finset Nat := {8, 17, 34, 59}

def parity5 (x : Nat) : Bool :=
  xor (xor (decide (x ∈ r₁)) (decide (x ∈ r₂)))
      (xor (decide (x ∈ r₃)) (xor (decide (x ∈ r₄)) (decide (x ∈ r₅))))

/-- The coefficients of the six base coordinates are bits 0 through 5.
    The remaining bits, grouped in pairs, record the exterior coordinates. -/
def basePoints : List Nat := [0,1,2,4,8,15]
def pairs : List (Nat × Nat) := (List.range 16).flatMap fun a =>
  ((List.range 16).filter fun b => a < b).map fun b => (a,b)

def baseBit (x : Nat) : Nat :=
  #[1,2,4,0,8,0,0,0,16,0,0,0,0,0,0,32][x]?.getD 0

def edgeBit (d : Nat) : Nat :=
  #[0,3,5,6,9,10,12,48,17,18,20,40,24,36,34,33][d]?.getD 0

def pairDelta (p : Nat × Nat) : Nat := p.1 ^^^ p.2
def vertexXor (d e t a b c : Nat) : Nat :=
  t ^^^ a ^^^ (if b=0 then 0 else d) ^^^ (if c=0 then 0 else e)
def exteriorBits (a b c : Nat) : Nat := 2^(6+a)+2^(8+b)+2^(10+c)
def tripleChoices : List (Nat × Nat × Nat) :=
  [(0,0,0),(0,0,1),(0,1,0),(0,1,1),(1,0,0),(1,0,1),(1,1,0),(1,1,1)]

/-- Rows with exactly one outside point in each layer. The relative XOR of
    the first points is `t`, so there are only 16 offsets per pair of nonzero
    differences, rather than a distinct computation for every shell. -/
def crossRows (d e t : Nat) : List Nat :=
  tripleChoices.filterMap (fun (a,b,c) =>
    let pt := baseBit (vertexXor d e t a b c)
    if pt=0 then none else some (exteriorBits a b c+pt))

/-- For each possible subset of relations record its F₂ sum and the union of
    its supports. A repair persists after deleting an outside point exactly
    when some subset summing to the base omits that point from its union. -/
def rowSubsets : List Nat → List (Nat × Nat)
  | [] => [(0,0)]
  | r::rs => let t := rowSubsets rs; t ++ t.map (fun (sum,used) => (r ^^^ sum,r ||| used))

/-- A cross-row subset can be repaired only if both coordinates in each
    pair have matching parity. Then the selected within-layer rows are
    uniquely determined by the parity of the first point in each pair.
    A relation with two full outside pairs exists only when their
    differences are equal. It is the XOR of those two within-layer rows
    and replacing it introduces no new exterior points. Thus ignoring
    these redundant relations preserves repairability after any deletion. -/
def completed (d e : Nat) (s : Nat × Nat) : Nat × Nat :=
  let ext := s.1 / 64
  let a := if ext.testBit 0 then 195 else 0
  let b := if ext.testBit 2 then 768+edgeBit d else 0
  let c := if ext.testBit 4 then 3072+edgeBit e else 0
  (s.1 ^^^ a ^^^ b ^^^ c,s.2 ||| a ||| b ||| c)

def minimalCore (d e t : Nat) : Bool :=
  let repairs := ((rowSubsets (crossRows d e t)).map (completed d e)).filter (fun s => s.1=63)
  !repairs.isEmpty && repairs.all (fun s => s.2 / 64 = 63)

def minimal (p q : Nat × Nat) : Bool :=
  minimalCore (pairDelta p) (pairDelta q) (p.1 ^^^ q.1)

def starCenters (d e : Nat) : List Nat :=
  (List.range 6).filter (fun i =>
    d≠1 && e≠1 && d≠e && (edgeBit 1).testBit i && (edgeBit d).testBit i && (edgeBit e).testBit i)

/-- A star with qualifying endpoints has a cross-layer triple summing to a
    base point outside its four star vertices. -/
def starCore (d e t : Nat) : Bool :=
  let used := (edgeBit 1 ||| edgeBit d) ||| edgeBit e
  !(starCenters d e).isEmpty && tripleChoices.any (fun (a,b,c) =>
    let w := baseBit (vertexXor d e t a b c)
    w ≠ 0 && (w &&& used) = 0)

def starRepair (p q : Nat × Nat) : Bool := starCore (pairDelta p) (pairDelta q) (p.1 ^^^ q.1)

def coreAgreement (d : Nat) : Bool :=
  d=0 || (((List.range 15).map (·+1)).all (fun e =>
    (List.range 16).all (fun t => minimalCore d e t == starCore d e t)))

def pairsFrom (a : Nat) : List (Nat × Nat) := ((List.range 16).filter fun b => a < b).map fun b => (a,b)
def sliceCount (a : Nat) : Nat :=
  ((pairsFrom a).flatMap (fun p => pairs.filter (minimal p))).length
def starSliceCount (a : Nat) : Nat :=
  ((pairsFrom a).flatMap (fun p => pairs.filter (starRepair p))).length
def normalizedCount : Nat := ∑ a : Fin 16, sliceCount a.val

def sliceExpected (a : Nat) : Nat :=
  [96,96,72,72,72,72,48,48,48,48,24,24,24,24,0,0][a]!
def sliceAgreement (a : Nat) : Bool :=
  (pairsFrom a).all (fun p => pairs.all (fun q => minimal p q == starRepair p q))

def stars : List (Nat × Nat) :=
  ((List.range 15).map (·+1)).flatMap (fun d =>
    ((List.range 15).map (·+1)).filterMap (fun e =>
      if (starCenters d e).isEmpty then none else some (d,e)))

def starsFrom (d : Nat) : List (Nat × Nat) := stars.filter (fun s => s.1=d)
def choicesWithDelta (d : Nat) : List (Nat × Nat) := pairs.filter (fun p => pairDelta p=d)
def starCount (d e : Nat) : Nat :=
  ((choicesWithDelta d).flatMap (fun p => (choicesWithDelta e).filter (starRepair p))).length

def perStarAgreement (d : Nat) : Bool := (starsFrom d).all (fun s => starCount s.1 s.2 == 32)

end P0304


