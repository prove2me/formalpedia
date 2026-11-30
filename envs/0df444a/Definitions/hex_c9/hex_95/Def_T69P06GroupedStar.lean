-- Prove2me | Definitions.hex_c9.hex_95.Def_T69P06GroupedStar
-- name    : T69P06GroupedStar
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T11:26:42.699995+00:00
-- url     : https://prove2.me/theorems/c995308c-3616-5787-8397-3e3f146f2621
-- title:
--   Grouped-star CNF IPS generators for arbitrary ordered block partitions
-- statement:
--   Def.lean represents an arbitrary contiguous block partition by a Boolean start marker at each variable index, with the first marker true. Block starts and block ends are finite sets; each block's prefix resets at its start and the grouped fallback multiplies its tail-prefix variables. Generators are Boolean axioms, the global unit, branch clauses, each local prefix forbidden-row clause, and the two distinct fallbacks. No block implication generator or placeholder is included. The Open target states matching joint-degree lower and upper bounds for all-singleton and other partitions, plus the source's uniform O(m+k) reaching-circuit size claim.
-- source:
--   P06 candidate grouped-star-ips-degree-classification; P06:419, P06:420, P06:411

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.ZMod.Basic
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Degrees

namespace P06GroupedStar
open Classical

noncomputable section

abbrev F2 := ZMod 2
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) F2

def xVar (m : ℕ) : Fin (2 * m + 1) := ⟨0, by omega⟩
def yVar (m : ℕ) (i : Fin m) : Fin (2 * m + 1) := ⟨i.val + 1, by omega⟩
def pVar (m : ℕ) (i : Fin m) : Fin (2 * m + 1) := ⟨m + i.val + 1, by omega⟩
def X {n : ℕ} (i : Fin n) : Poly n := MvPolynomial.X i
def boolAxiom {n : ℕ} (i : Fin n) : Poly n := X i * X i + X i
def falseAt {n : ℕ} (v : Poly n) (b : Bool) : Poly n := if b then v else 1 + v

def pointIndicator {n t : ℕ} (vars : Fin t → Fin n) (a : Fin t → Bool) : Poly n :=
  ∏ i : Fin t, falseAt (X (vars i)) (a i)
def prefixOK (prev y cur : Bool) : Bool := cur == (prev && !y)

def firstPrefixBad (m : ℕ) (i : Fin m) : List (Poly (2 * m + 1)) :=
  (Finset.univ.filter (fun a : Fin 2 → Bool => a 1 != !a 0)).toList.map fun a =>
    pointIndicator (fun j => if j.val = 0 then yVar m i else pVar m i) a
def laterPrefixBad (m : ℕ) (i : Fin m) (hi : i.val > 0) : List (Poly (2 * m + 1)) :=
  (Finset.univ.filter (fun a : Fin 3 → Bool => !prefixOK (a 0) (a 1) (a 2))).toList.map fun a =>
    pointIndicator (fun j =>
      if j.val = 0 then pVar m ⟨i.val - 1, by omega⟩
      else if j.val = 1 then yVar m i else pVar m i) a

/-- Each true start marker resets the prefix; all other positions continue it. -/
def prefixBad (m : ℕ) (blockStart : Fin m → Bool) (i : Fin m) :
    List (Poly (2 * m + 1)) :=
  if h : i.val = 0 ∨ blockStart i = true then firstPrefixBad m i
  else laterPrefixBad m i (by
    have hi : i.val ≠ 0 := by
      intro hz
      exact h (Or.inl hz)
    exact Nat.pos_of_ne_zero hi)

def blockStarts (m : ℕ) (blockStart : Fin m → Bool) : Finset (Fin m) :=
  Finset.univ.filter fun i => blockStart i = true

/-- A position ends its block when the next position starts one, or at m−1. -/
def blockEnds (m : ℕ) (blockStart : Fin m → Bool) : Finset (Fin m) :=
  Finset.univ.filter fun i =>
    if h : i.val + 1 < m then blockStart ⟨i.val + 1, h⟩ = true else True

def blockCount (m : ℕ) (blockStart : Fin m → Bool) : ℕ :=
  (blockStarts m blockStart).card
def blockTailPolynomial (m : ℕ) (i : Fin m) : Poly (2 * m + 1) :=
  X (pVar m i)
def globalFallback (m : ℕ) : Poly (2 * m + 1) :=
  X (xVar m) * ∏ i : Fin m, (1 + X (yVar m i))
def groupedFallback (m : ℕ) (blockStart : Fin m → Bool) : Poly (2 * m + 1) :=
  X (xVar m) * ∏ i ∈ blockEnds m blockStart, blockTailPolynomial m i

/-- Specified original generators; block-implication clauses are excluded. -/
def originalGenerators (m : ℕ) (blockStart : Fin m → Bool) :
    List (Poly (2 * m + 1)) :=
  (Finset.univ.toList.map (boolAxiom (n := 2 * m + 1))) ++
  [1 + X (xVar m)] ++
  (Finset.univ.toList.map fun i : Fin m => X (xVar m) * X (yVar m i)) ++
  (Finset.univ.toList.flatMap (prefixBad m blockStart)) ++
  [globalFallback m, groupedFallback m blockStart]

def jointVariables (m : ℕ) (blockStart : Fin m → Bool) :=
  Sum (Fin (2 * m + 1)) (Fin (originalGenerators m blockStart).length)
abbrev JointPoly (m : ℕ) (blockStart : Fin m → Bool) :=
  MvPolynomial (jointVariables m blockStart) F2
def zeroPlaceholders (m : ℕ) (blockStart : Fin m → Bool) :
    jointVariables m blockStart → Poly (2 * m + 1)
  | Sum.inl i => X i
  | Sum.inr _ => 0
def substituteGenerators (m : ℕ) (blockStart : Fin m → Bool) :
    jointVariables m blockStart → Poly (2 * m + 1)
  | Sum.inl i => X i
  | Sum.inr j => (originalGenerators m blockStart).getD j.val 0

def isIPSCertificate (m : ℕ) (blockStart : Fin m → Bool)
    (C : JointPoly m blockStart) : Prop :=
  MvPolynomial.aeval (zeroPlaceholders m blockStart) C = 0 ∧
  MvPolynomial.aeval (substituteGenerators m blockStart) C = 1
def IPSDegreeAtMost (m : ℕ) (blockStart : Fin m → Bool) (d : ℕ) : Prop :=
  ∃ C : JointPoly m blockStart,
    isIPSCertificate m blockStart C ∧ C.totalDegree ≤ d
def IPSDegreeAtLeast (m : ℕ) (blockStart : Fin m → Bool) (d : ℕ) : Prop :=
  ∀ C : JointPoly m blockStart,
    isIPSCertificate m blockStart C → d ≤ C.totalDegree

inductive Gate (ι : Type*) where
  | input (i : ι)
  | constant (c : F2)
  | add (left right : ℕ)
  | mul (left right : ℕ)
  deriving DecidableEq
structure ArithmeticCircuit (ι : Type*) where
  gates : List (Gate ι)
  output : ℕ
  output_lt : output < gates.length
  referencesEarlier : ∀ pos, ∀ hpos : pos < gates.length,
    match gates[pos]? with
    | some (.add a b) => a < pos ∧ b < pos
    | some (.mul a b) => a < pos ∧ b < pos
    | _ => True
def evalGate {ι R : Type*} [Zero R] [One R] [Add R] [Mul R]
    (input : ι → R) (values : List R) : Gate ι → R
  | .input i => input i
  | .constant c => if c = 1 then 1 else 0
  | .add a b => values.getD a 0 + values.getD b 0
  | .mul a b => values.getD a 0 * values.getD b 0
def evalCircuit {ι R : Type*} [Zero R] [One R] [Add R] [Mul R]
    (c : ArithmeticCircuit ι) (input : ι → R) : R :=
  let values := c.gates.foldl (fun xs gate => xs ++ [evalGate input xs gate]) []
  values.getD c.output 0
def circuitSize {ι : Type*} (c : ArithmeticCircuit ι) : ℕ := c.gates.length
def certificateCircuit (m : ℕ) (blockStart : Fin m → Bool) :=
  ArithmeticCircuit (jointVariables m blockStart)
def circuitIsIPSCertificate (m : ℕ) (blockStart : Fin m → Bool)
    (c : certificateCircuit m blockStart) : Prop :=
  MvPolynomial.aeval (zeroPlaceholders m blockStart)
      (evalCircuit c
        (fun i => (MvPolynomial.X i : JointPoly m blockStart)) :
        JointPoly m blockStart) = 0 ∧
  MvPolynomial.aeval (substituteGenerators m blockStart)
      (evalCircuit c
        (fun i => (MvPolynomial.X i : JointPoly m blockStart)) :
        JointPoly m blockStart) = 1

/-- Start markers encode arbitrary ordered contiguous nonempty blocks. -/
def BlockShape (m : ℕ) (blockStart : Fin m → Bool) : Prop :=
  ∃ hm : 0 < m, blockStart ⟨0, hm⟩ = true
def AllBlocksAreUnits (m : ℕ) (blockStart : Fin m → Bool) : Prop :=
  ∀ i : Fin m, blockStart i = true
def classifiedDegree (m : ℕ) (blockStart : Fin m → Bool) : ℕ :=
  if AllBlocksAreUnits m blockStart then blockCount m blockStart
  else blockCount m blockStart + 1

/-- Exact Open target for arbitrary ordered block partitions; degree is joint
total degree, and the reaching circuit has the source's O(m+k) size bound. -/
def GroupedStarOpenTarget : Prop :=
  ∃ c : ℕ, ∀ m (blockStart : Fin m → Bool), BlockShape m blockStart →
    let k := blockCount m blockStart
    let d := classifiedDegree m blockStart
    IPSDegreeAtMost m blockStart d ∧ IPSDegreeAtLeast m blockStart d ∧
    ∃ C₀ : certificateCircuit m blockStart,
      circuitIsIPSCertificate m blockStart C₀ ∧
      (evalCircuit C₀
        (fun i => (MvPolynomial.X i : JointPoly m blockStart))).totalDegree ≤ d ∧
      circuitSize C₀ ≤ c * (m + k + 1)
end
end P06GroupedStar


