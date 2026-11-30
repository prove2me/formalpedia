-- Prove2me | Definitions.hex_46.hex_1f.Def_T69P06BlockImplications
-- name    : T69P06BlockImplications
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T11:14:29.734963+00:00
-- url     : https://prove2.me/theorems/461f8f73-3826-5f3d-bdba-2f416b5046cb
-- title:
--   The exact block-star IPS generator and circuit model
-- statement:
--   Original variables are x, y_i, and prefix variables p_i, reset independently for each block. Prefix definitions are encoded by one falsifying-assignment generator per forbidden local truth-table row. Global and grouped fallback generators remain separate, and each added block implication x(1+q_j) is a separate generator/placeholder. IPS certificates are polynomials in the original variables and one independent placeholder variable per listed generator; joint semantic degree is total degree before substitution. The O(k) witness attaining degree at most k is measured in a topologically ordered arithmetic circuit.
-- source:
--   P06 candidate event P06:412; source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.ZMod.Basic
import Lean.Elab.Tactic.Omega

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Degrees
namespace P06StarAddedImplications
noncomputable section

abbrev F2 := ZMod 2
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) F2

/-- Original variables are x, then y₀,…,yₘ₋₁, then p₀,…,pₘ₋₁. -/
def xVar (m : ℕ) : Fin (2 * m + 1) := ⟨0, by omega⟩
def yVar (m : ℕ) (i : Fin m) : Fin (2 * m + 1) := ⟨i.val + 1, by omega⟩
def pVar (m : ℕ) (i : Fin m) : Fin (2 * m + 1) := ⟨m + i.val + 1, by omega⟩
def X {n : ℕ} (i : Fin n) : Poly n := MvPolynomial.X i

def boolAxiom {n : ℕ} (i : Fin n) : Poly n := X i * X i + X i

def falseAt {n : ℕ} (v : Poly n) (b : Bool) : Poly n := if b then v else 1 + v

/-- Indicator polynomial of one Boolean assignment on a finite variable set. -/
def pointIndicator {n t : ℕ} (vars : Fin t → Fin n) (a : Fin t → Bool) : Poly n :=
  ∏ i : Fin t, falseAt (X (vars i)) (a i)

/-- Within each block, pᵢ = pᵢ₋₁(1+yᵢ), with the initial prefix equal to 1. -/
def prefixOK (prev y cur : Bool) : Bool := cur == (prev && !y)

def firstPrefixBad (m : ℕ) (i : Fin m) : List (Poly (2 * m + 1)) :=
  (Finset.univ.filter (fun a : Fin 2 → Bool => a 1 != !a 0)).toList.map fun a =>
    pointIndicator (fun j => if j.val = 0 then yVar m i else pVar m i) a

def laterPrefixBad (m : ℕ) (i : Fin m) (hi : i.val > 0) : List (Poly (2 * m + 1)) :=
  (Finset.univ.filter (fun a : Fin 3 → Bool => !prefixOK (a 0) (a 1) (a 2))).toList.map fun a =>
    pointIndicator (fun j =>
      if j.val = 0 then pVar m ⟨i.val - 1, by omega⟩
      else if j.val = 1 then yVar m i else pVar m i) a

def prefixBad (m r : ℕ) (i : Fin m) : List (Poly (2 * m + 1)) :=
  if h : i.val % r = 0 then firstPrefixBad m i
  else laterPrefixBad m i (by
    have hne : i.val ≠ 0 := by
      intro hzero
      apply h
      simp [hzero]
    exact Nat.pos_of_ne_zero hne)

def blockCount (m r : ℕ) : ℕ := (m + r - 1) / r

def blockTail (m r : ℕ) (j : ℕ) : Fin (2 * m + 1) :=
  ⟨m + min ((j + 1) * r) m, by omega⟩

def blockTailPolynomial (m r : ℕ) (j : ℕ) : Poly (2 * m + 1) :=
  X (blockTail m r j)

def blockIndices (m r : ℕ) (j : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i => i.val / r = j

def blockViolation (m r : ℕ) (j : ℕ) : Poly (2 * m + 1) :=
  X (xVar m) * (1 + blockTailPolynomial m r j)

def globalFallback (m : ℕ) : Poly (2 * m + 1) :=
  X (xVar m) * ∏ i : Fin m, (1 + X (yVar m i))

def groupedFallback (m r : ℕ) : Poly (2 * m + 1) :=
  X (xVar m) * ∏ j ∈ Finset.range (blockCount m r), blockTailPolynomial m r j

/-- Each list member is a separate original IPS placeholder/generator.
The prefix truth-table clauses are not replaced by a polynomial equation. -/
def originalGenerators (m r : ℕ) : List (Poly (2 * m + 1)) :=
  (Finset.univ.toList.map (boolAxiom (n := 2 * m + 1))) ++
  [1 + X (xVar m)] ++
  (Finset.univ.toList.map fun i : Fin m => X (xVar m) * X (yVar m i)) ++
  (Finset.univ.toList.flatMap (prefixBad m r)) ++
  [globalFallback m, groupedFallback m r] ++
  (Finset.range (blockCount m r)).toList.map (blockViolation m r)

def jointVariables (m r : ℕ) := Sum (Fin (2 * m + 1)) (Fin (originalGenerators m r).length)
abbrev JointPoly (m r : ℕ) := MvPolynomial (jointVariables m r) F2

/-- Zeroing all IPS placeholders leaves a polynomial in the original variables. -/
def zeroPlaceholders (m r : ℕ) : jointVariables m r → Poly (2 * m + 1)
  | Sum.inl i => X i
  | Sum.inr _ => 0

/-- Substitute each original placeholder by its own generator in the exact list above. -/
def substituteGenerators (m r : ℕ) : jointVariables m r → Poly (2 * m + 1)
  | Sum.inl i => X i
  | Sum.inr j => (originalGenerators m r).getD j.val 0
def isIPSCertificate (m r : ℕ) (C : JointPoly m r) : Prop :=
  MvPolynomial.aeval (zeroPlaceholders m r) C = 0 ∧
  MvPolynomial.aeval (substituteGenerators m r) C = 1


def IPSDegreeAtMost (m r d : ℕ) : Prop :=
  ∃ C : JointPoly m r, isIPSCertificate m r C ∧ C.totalDegree ≤ d

def IPSDegreeAtLeast (m r d : ℕ) : Prop :=
  ∀ C : JointPoly m r, isIPSCertificate m r C → d ≤ C.totalDegree

/-- Straight-line arithmetic gates use topologically earlier register numbers. -/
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

def certificateCircuit (m r : ℕ) := ArithmeticCircuit (jointVariables m r)

def circuitIsIPSCertificate (m r : ℕ) (c : certificateCircuit m r) : Prop :=
  MvPolynomial.aeval (zeroPlaceholders m r)
      (evalCircuit c (fun i => (MvPolynomial.X i : JointPoly m r)) : JointPoly m r) = 0 ∧
  MvPolynomial.aeval (substituteGenerators m r)
      (evalCircuit c (fun i => (MvPolynomial.X i : JointPoly m r)) : JointPoly m r) = 1

/-- Faithful Open target: the prescribed partition has k=ceil(m/r) nonempty
contiguous blocks of at most r variables, and each added clause has its own
placeholder (the final list entries are not merged with either fallback). -/
def StarShape (m r : ℕ) : Prop :=
  0 < m ∧ 0 < r ∧
  let k := blockCount m r
  (∀ j < k, (blockIndices m r j).Nonempty ∧ (blockIndices m r j).card ≤ r) ∧
  (∀ i : Fin m, ∃ j < k, i ∈ blockIndices m r j)

/-- Uniform Open theorem: exact degree k and one universal linear gate bound.
Every block implication remains a separate generator in originalGenerators. -/
def StarAddedOpenTarget : Prop :=
  ∃ c : ℕ, ∀ m r, StarShape m r →
    let k := blockCount m r
    IPSDegreeAtMost m r k ∧ IPSDegreeAtLeast m r k ∧
    ∃ C₀ : certificateCircuit m r,
      circuitIsIPSCertificate m r C₀ ∧
      (evalCircuit C₀ (fun i => (MvPolynomial.X i : JointPoly m r))).totalDegree ≤ k ∧
      circuitSize C₀ ≤ c * (k + 1)

end
end P06StarAddedImplications


