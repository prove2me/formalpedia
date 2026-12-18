-- Prove2me | Definitions.hex_0f.hex_1a.Def_P06_RepairCircuitBundle
-- name    : P06_RepairCircuitBundle
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T07:01:13.901748+00:00
-- url     : https://prove2.me/theorems/0f1a433c-20aa-5693-b29d-ecf386feb5b2
-- title:
--   Boolean repair certificates and finite arithmetic DAGs
-- statement:
--   Over F₂, defines the product-of-squares discrepancy, Boolean constraint slots, slot-linear and unrestricted repairs, and shared arithmetic DAGs with input and gate counts.
-- source:
--   Auxiliary certificate-degree separation and explicit-circuit construction for the P06 Boolean-lift research program. This result does not establish the full P06 conjecture.

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.ZMod.Basic
import Definitions.hex_13.hex_d3.Def_P06BooleanLift

open scoped BigOperators
open MvPolynomial

namespace P06RepairSeparation

abbrev K := Definitions.Def_P06BooleanLift.K
abbrev Vars (n : ℕ) := Definitions.Def_P06BooleanLift.Vars n
abbrev SourceVars (n : ℕ) := Definitions.Def_P06BooleanLift.SourceVars n
abbrev Poly (α : Type*) := Definitions.Def_P06BooleanLift.Poly α

open Definitions.Def_P06BooleanLift

universe u

noncomputable section

variable {n : ℕ}

def target (n : ℕ) : Poly (Vars n) :=
  (∏ i : Vars n, (X i : Poly (Vars n)) ^ 2) +
    ∏ i : Vars n, (X i : Poly (Vars n))

def booleanMap : SourceVars n → Poly (Vars n) :=
  Sum.elim (fun i => (X i : Poly (Vars n)))
    (fun i => (X i : Poly (Vars n)) ^ 2 + X i)

def zeroMap : SourceVars n → Poly (Vars n) :=
  Sum.elim (fun i => (X i : Poly (Vars n))) (fun _ => 0)

def slotLinearSource (H : Vars n → Poly (Vars n)) : Poly (SourceVars n) :=
  ∑ i : Vars n, (X (Sum.inr i) : Poly (SourceVars n)) *
    MvPolynomial.rename Sum.inl (H i)

def IsSlotLinearRepair (H : Vars n → Poly (Vars n)) : Prop :=
  MvPolynomial.aeval zeroMap (slotLinearSource H) = 0 ∧
  MvPolynomial.aeval booleanMap (slotLinearSource H) = target n

def unrestrictedSource (n : ℕ) : Poly (SourceVars n) :=
  (∏ i : Vars n,
      ((X (Sum.inl i) : Poly (SourceVars n)) + X (Sum.inr i))) +
    ∏ i : Vars n, (X (Sum.inl i) : Poly (SourceVars n))

inductive CircuitWire (α : Type u) : ℕ → Type (u + 1)
  | input {m : ℕ} (x : α) : CircuitWire α m
  | gate {m : ℕ} (i : Fin m) : CircuitWire α m

inductive ArithmeticCircuit (α : Type u) : ℕ → Type (u + 1)
  | nil : ArithmeticCircuit α 0
  | constant {m : ℕ} (c : ArithmeticCircuit α m) (k : K) :
      ArithmeticCircuit α (m + 1)
  | add {m : ℕ} (c : ArithmeticCircuit α m)
      (a b : CircuitWire α m) : ArithmeticCircuit α (m + 1)
  | mul {m : ℕ} (c : ArithmeticCircuit α m)
      (a b : CircuitWire α m) : ArithmeticCircuit α (m + 1)

noncomputable def ArithmeticCircuit.evalWire {α : Type u} :
    {m : ℕ} → ArithmeticCircuit α m → CircuitWire α m → Poly α
  | 0, .nil, .input x => X x
  | 0, .nil, .gate i => Fin.elim0 i
  | m + 1, .constant c k, .input x => X x
  | m + 1, .constant c k, .gate i =>
      Fin.lastCases (C k) (fun j => c.evalWire (.gate j)) i
  | m + 1, .add c a b, .input x => X x
  | m + 1, .add c a b, .gate i =>
      Fin.lastCases (c.evalWire a + c.evalWire b)
        (fun j => c.evalWire (.gate j)) i
  | m + 1, .mul c a b, .input x => X x
  | m + 1, .mul c a b, .gate i =>
      Fin.lastCases (c.evalWire a * c.evalWire b)
        (fun j => c.evalWire (.gate j)) i

def CircuitWire.weaken {α : Type u} {m k : ℕ} (h : m ≤ k) :
    CircuitWire α m → CircuitWire α k
  | .input x => .input x
  | .gate i => .gate (Fin.castLE h i)

def ArithmeticCircuit.size {α : Type u} [Fintype α] {m : ℕ}
    (_c : ArithmeticCircuit α m) : ℕ :=
  Fintype.card α + m

def CircuitWire.weakenSucc {α : Type u} {m : ℕ} :
    CircuitWire α m → CircuitWire α (m + 1)
  | .input x => .input x
  | .gate i => .gate i.castSucc

structure RepairCircuitState (n : ℕ) where
  gates : ℕ
  circuit : ArithmeticCircuit (SourceVars n) gates
  partialValue : CircuitWire (SourceVars n) gates
  suffix : CircuitWire (SourceVars n) gates

def repairCircuitBase (n : ℕ) : RepairCircuitState n where
  gates := 2
  circuit := ArithmeticCircuit.constant
    (ArithmeticCircuit.constant ArithmeticCircuit.nil 0) 1
  partialValue := .gate (Fin.castSucc (0 : Fin 1))
  suffix := .gate (Fin.last 1)

def repairCircuitStep {n : ℕ} (s : RepairCircuitState n) (i : Vars n) :
    RepairCircuitState n := by
  let c₁ := ArithmeticCircuit.mul s.circuit
    (.input (Sum.inl i)) (.input (Sum.inl i))
  let square₁ : CircuitWire (SourceVars n) (s.gates + 1) :=
    .gate (Fin.last s.gates)
  let partial₁ := CircuitWire.weakenSucc s.partialValue
  let suffix₁ := CircuitWire.weakenSucc s.suffix
  let c₂ := ArithmeticCircuit.mul c₁ square₁ partial₁
  let squarePartial₂ : CircuitWire (SourceVars n) (s.gates + 1 + 1) :=
    .gate (Fin.last (s.gates + 1))
  let suffix₂ := CircuitWire.weakenSucc suffix₁
  let c₃ := ArithmeticCircuit.mul c₂ (.input (Sum.inr i)) suffix₂
  let newTerm₃ : CircuitWire (SourceVars n) (s.gates + 1 + 1 + 1) :=
    .gate (Fin.last (s.gates + 1 + 1))
  let squarePartial₃ := CircuitWire.weakenSucc squarePartial₂
  let c₄ := ArithmeticCircuit.add c₃ squarePartial₃ newTerm₃
  let partial₄ : CircuitWire (SourceVars n) (s.gates + 1 + 1 + 1 + 1) :=
    .gate (Fin.last (s.gates + 1 + 1 + 1))
  let suffix₄ := CircuitWire.weakenSucc (CircuitWire.weakenSucc suffix₂)
  let c₅ := ArithmeticCircuit.mul c₄ (.input (Sum.inl i)) suffix₄
  let newSuffix₅ : CircuitWire (SourceVars n) (s.gates + 1 + 1 + 1 + 1 + 1) :=
    .gate (Fin.last (s.gates + 1 + 1 + 1 + 1))
  exact
    { gates := s.gates + 1 + 1 + 1 + 1 + 1
      circuit := c₅
      partialValue := CircuitWire.weakenSucc partial₄
      suffix := newSuffix₅ }

noncomputable def listProductX {n : ℕ} (xs : List (Vars n)) : Poly (Vars n) :=
  (xs.map fun i => (X i : Poly (Vars n))).prod

noncomputable def listProductSource {n : ℕ} (xs : List (Vars n)) :
    Poly (SourceVars n) :=
  (xs.map fun i => (X (Sum.inl i) : Poly (SourceVars n))).prod

noncomputable def listProductSquare {n : ℕ} (xs : List (Vars n)) : Poly (Vars n) :=
  (xs.map fun i => (X i : Poly (Vars n)) ^ 2).prod

noncomputable def repairList {n : ℕ} : List (Vars n) → Poly (SourceVars n)
  | [] => 0
  | i :: is =>
      X (Sum.inr i) * listProductSource is +
        X (Sum.inl i) ^ 2 * repairList is

def repairCircuitBuild {n : ℕ} : List (Vars n) → RepairCircuitState n
  | [] => repairCircuitBase n
  | i :: is => repairCircuitStep (repairCircuitBuild is) i

noncomputable def listProductShiftSource {n : ℕ} (xs : List (Vars n)) :
    Poly (SourceVars n) :=
  (xs.map fun i =>
    (X (Sum.inl i) : Poly (SourceVars n)) + X (Sum.inr i)).prod

structure UnrestrictedCircuitState (n : ℕ) where
  gates : ℕ
  circuit : ArithmeticCircuit (SourceVars n) gates
  shiftedProduct : CircuitWire (SourceVars n) gates
  xProduct : CircuitWire (SourceVars n) gates

def unrestrictedCircuitBase (n : ℕ) : UnrestrictedCircuitState n where
  gates := 1
  circuit := ArithmeticCircuit.constant ArithmeticCircuit.nil 1
  shiftedProduct := .gate (Fin.last 0)
  xProduct := .gate (Fin.last 0)

def unrestrictedCircuitStep {n : ℕ} (s : UnrestrictedCircuitState n)
    (i : Vars n) : UnrestrictedCircuitState n := by
  let c₁ := ArithmeticCircuit.add s.circuit
    (.input (Sum.inl i)) (.input (Sum.inr i))
  let sumWire : CircuitWire (SourceVars n) (s.gates + 1) :=
    .gate (Fin.last s.gates)
  let shifted₁ := CircuitWire.weakenSucc s.shiftedProduct
  let xProduct₁ := CircuitWire.weakenSucc s.xProduct
  let c₂ := ArithmeticCircuit.mul c₁ sumWire shifted₁
  let shifted₂ : CircuitWire (SourceVars n) (s.gates + 1 + 1) :=
    .gate (Fin.last (s.gates + 1))
  let xProduct₂ := CircuitWire.weakenSucc xProduct₁
  let c₃ := ArithmeticCircuit.mul c₂ (.input (Sum.inl i)) xProduct₂
  let xProduct₃ : CircuitWire (SourceVars n) (s.gates + 1 + 1 + 1) :=
    .gate (Fin.last (s.gates + 1 + 1))
  exact
    { gates := s.gates + 1 + 1 + 1
      circuit := c₃
      shiftedProduct := CircuitWire.weakenSucc shifted₂
      xProduct := xProduct₃ }

def unrestrictedCircuitBuild {n : ℕ} : List (Vars n) → UnrestrictedCircuitState n
  | [] => unrestrictedCircuitBase n
  | i :: is => unrestrictedCircuitStep (unrestrictedCircuitBuild is) i

def unrestrictedCircuitOutput {n : ℕ} (s : UnrestrictedCircuitState n) :
    ArithmeticCircuit (SourceVars n) (s.gates + 1) :=
  ArithmeticCircuit.add s.circuit s.shiftedProduct s.xProduct

end

def allVariablesList (n : ℕ) : List (Vars n) :=
  List.finRange n

noncomputable section

/-- Complete machine-reusable statement for the two finite shared-DAG witnesses. -/
def P06_12_CircuitStatement (n : ℕ) (_hn : 1 ≤ n) : Prop :=
    (allVariablesList n).Nodup ∧
    IsCertificate (target n) (repairList (allVariablesList n)) ∧
    (∃ H : Vars n → Poly (Vars n),
      IsSlotLinearRepair H ∧
        IsCertificate (target n) (slotLinearSource H) ∧
        repairList (allVariablesList n) = slotLinearSource H) ∧
    (repairList (allVariablesList n)).totalDegree = 2 * n - 1 ∧
    (∀ H : Vars n → Poly (Vars n), IsSlotLinearRepair H →
      2 * n - 1 ≤ (slotLinearSource H).totalDegree) ∧
    (repairCircuitBuild (allVariablesList n)).circuit.evalWire
      (repairCircuitBuild (allVariablesList n)).partialValue =
        repairList (allVariablesList n) ∧
    (repairCircuitBuild (allVariablesList n)).gates = 5 * n + 2 ∧
    (repairCircuitBase n).gates = 2 ∧
    (repairCircuitBuild (allVariablesList n)).circuit.size = 7 * n + 2 ∧
    (unrestrictedCircuitOutput
      (unrestrictedCircuitBuild (allVariablesList n))).evalWire
        (.gate (Fin.last (unrestrictedCircuitBuild (allVariablesList n)).gates)) =
      unrestrictedSource n ∧
    IsCertificate (target n) (unrestrictedSource n) ∧
    (unrestrictedSource n).totalDegree = n ∧
    (∀ S : Poly (SourceVars n), IsCertificate (target n) S → n ≤ S.totalDegree) ∧
    (unrestrictedCircuitBuild (allVariablesList n)).gates + 1 = 3 * n + 2 ∧
    (unrestrictedCircuitBase n).gates = 1 ∧
    (unrestrictedCircuitOutput
      (unrestrictedCircuitBuild (allVariablesList n))).size = 5 * n + 2

end
end P06RepairSeparation


