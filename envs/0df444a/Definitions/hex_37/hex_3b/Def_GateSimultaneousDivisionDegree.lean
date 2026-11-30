-- Prove2me | Definitions.hex_37.hex_3b.Def_GateSimultaneousDivisionDegree
-- name    : GateSimultaneousDivisionDegree
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T12:30:52.346789+00:00
-- url     : https://prove2.me/theorems/373b5caa-9f28-566c-b24e-ee788425925a
-- title:
--   Topological F₂ arithmetic DAGs and simultaneous gate quotients
-- statement:
--   Def.lean defines the source DAG and a concrete auxiliary-DAG builder. MainClaim connects each GateData.original to independently evaluated source gates and each GateData.shifted to the explicit MvPolynomial.eval₂ substitution, then requires the builder's topological validity and shifted/quotient output semantics, all per-gate identities and termwise degree bounds, and the 2N+5m+3mN node bound. Given-polynomial input leaves are counted; internal circuits for bᵢ,Qᵢ and construction-time zero-perturbation tests are excluded.
-- source:
--   P06 candidate event P06:355; source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators

noncomputable section
namespace GateSimultaneousDivisionDegree

abbrev F2 := ZMod 2

inductive Var (n m : ℕ)
  | input (i : Fin n)
  | certificate (i : Fin m)
  deriving DecidableEq

abbrev Poly (n m : ℕ) := MvPolynomial (Var n m) F2
abbrev InputPoly (n : ℕ) := MvPolynomial (Fin n) F2

/-- A division-free arithmetic circuit is a topologically ordered list of gates.
Wire references are natural-number indices into the preceding gate list. -/
inductive Gate (n m : ℕ)
  | variable (v : Var n m)
  | constant (c : F2)
  | add (left right : ℕ)
  | mul (left right : ℕ)

structure Circuit (n m : ℕ) where
  gates : Array (Gate n m)
  output : ℕ

def Gate.refsBefore {n m : ℕ} : Gate n m → ℕ → Prop
  | .add l r, j => l < j ∧ r < j
  | .mul l r, j => l < j ∧ r < j
  | .variable _, _ => True
  | .constant _, _ => True

def Circuit.IsTopological {n m : ℕ} (C : Circuit n m) : Prop :=
  C.output < C.gates.size ∧
    ∀ j, j < C.gates.size →
      (C.gates.getD j (.constant 0)).refsBefore j

def liftInputPoly {n m : ℕ} (p : InputPoly n) : Poly n m :=
  MvPolynomial.eval₂ MvPolynomial.C (fun i => MvPolynomial.X (Var.input i)) p

def perturbation {n m : ℕ} (b q : Fin m → InputPoly n) (i : Fin m) : Poly n m :=
  liftInputPoly (b i * q i)

def certificateWeight {n m : ℕ} (b q : Fin m → InputPoly n) : Fin m → ℕ :=
  fun i => max 1 (liftInputPoly (n := n) (m := m) (b i * q i)).totalDegree

def variableWeight {n m : ℕ} (b q : Fin m → InputPoly n) : Var n m → ℕ
  | .input _ => 1
  | .certificate i => certificateWeight b q i

/-- A gate record stores both evaluations and the simultaneous quotient at
every constraint. Its degree is the weighted syntactic degree of that gate. -/
structure GateData (n m : ℕ) where
  original : Poly n m
  shifted : Poly n m
  quotients : Fin m → Poly n m
  degree : ℕ

def zeroGateData {n m : ℕ} : GateData n m :=
  ⟨0, 0, fun _ => 0, 0⟩

def gateDataAt {n m : ℕ} (b q : Fin m → InputPoly n)
    (values : Array (GateData n m)) (g : Gate n m) : GateData n m :=
  match g with
  | .variable (.input i) =>
      let x := MvPolynomial.X (Var.input i)
      ⟨x, x, fun _ => 0, 1⟩
  | .variable (.certificate i) =>
      let y := MvPolynomial.X (Var.certificate i)
      let delta := perturbation b q i
      let h : Fin m → Poly n m :=
        fun j => if delta = 0 then 0 else if j = i then liftInputPoly (q i) else 0
      ⟨y, y + delta, h, certificateWeight b q i⟩
  | .constant c =>
      let x := MvPolynomial.C c
      ⟨x, x, fun _ => 0, 0⟩
  | .add l r =>
      let u := values.getD l zeroGateData
      let v := values.getD r zeroGateData
      ⟨u.original + v.original, u.shifted + v.shifted,
        fun i => u.quotients i + v.quotients i, max u.degree v.degree⟩
  | .mul l r =>
      let u := values.getD l zeroGateData
      let v := values.getD r zeroGateData
      ⟨u.original * v.original, u.shifted * v.shifted,
        fun i => u.shifted * v.quotients i + v.original * u.quotients i,
        u.degree + v.degree⟩

def Circuit.gateData {n m : ℕ} (b q : Fin m → InputPoly n)
    (C : Circuit n m) : Array (GateData n m) :=
  C.gates.foldl (fun values gate => values.push (gateDataAt b q values gate)) #[]

def Circuit.outputData {n m : ℕ} (b q : Fin m → InputPoly n)
    (C : Circuit n m) : GateData n m :=
  (C.gateData b q).getD C.output zeroGateData

/-- Evaluate each source gate in the original F₂ polynomial ring. -/
def evalSourceGate {n m : ℕ} (values : Array (Poly n m)) : Gate n m → Poly n m
  | .variable v => MvPolynomial.X v
  | .constant c => MvPolynomial.C c
  | .add l r => values.getD l 0 + values.getD r 0
  | .mul l r => values.getD l 0 * values.getD r 0

def Circuit.originalValues {n m : ℕ} (C : Circuit n m) : Array (Poly n m) :=
  C.gates.foldl (fun values gate => values.push (evalSourceGate values gate)) #[]

def Circuit.originalValue {n m : ℕ} (C : Circuit n m) (j : ℕ) : Poly n m :=
  (C.originalValues).getD j 0

/-- The genuine polynomial-ring endomorphism for all simultaneous substitutions. -/
def substitutionVariable {n m : ℕ} (b q : Fin m → InputPoly n) : Var n m → Poly n m
  | .input i => MvPolynomial.X (.input i)
  | .certificate i =>
      MvPolynomial.X (.certificate i) + perturbation b q i

def Circuit.substitutedOriginalValue {n m : ℕ} (b q : Fin m → InputPoly n)
    (C : Circuit n m) (j : ℕ) : Poly n m :=
  MvPolynomial.eval₂ MvPolynomial.C (substitutionVariable b q) (C.originalValue j)

/-- Weighted degree of a polynomial is defined termwise over its support. -/
def HasWeightedDegreeAtMost {n m : ℕ} (w : Var n m → ℕ) (p : Poly n m) (d : ℕ) : Prop :=
  ∀ e ∈ p.support, (e.sum fun v k => k * w v) ≤ d

def GateDataInvariant {n m : ℕ} (b q : Fin m → InputPoly n)
    (d : GateData n m) : Prop :=
  d.shifted + d.original = ∑ i : Fin m, liftInputPoly (b i) * d.quotients i ∧
    ∀ i : Fin m,
      (perturbation b q i = 0 → d.quotients i = 0) ∧
      HasWeightedDegreeAtMost (variableWeight b q)
        (liftInputPoly (b i) * d.quotients i) d.degree


inductive AuxGate (n m : ℕ)
  | variable (v : Var n m)
  | inputPolynomial (p : InputPoly n)
  | constant (c : F2)
  | add (left right : ℕ)
  | mul (left right : ℕ)

def Gate.toAux {n m : ℕ} : Gate n m → AuxGate n m
  | .variable v => .variable v
  | .constant c => .constant c
  | .add l r => .add l r
  | .mul l r => .mul l r

def AuxGate.refsBefore {n m : ℕ} : AuxGate n m → ℕ → Prop
  | .add l r, j => l < j ∧ r < j
  | .mul l r, j => l < j ∧ r < j
  | .variable _, _ | .inputPolynomial _, _ | .constant _, _ => True

def evalAuxGate {n m : ℕ} (values : Array (Poly n m)) : AuxGate n m → Poly n m
  | .variable v => MvPolynomial.X v
  | .inputPolynomial p => liftInputPoly p
  | .constant c => MvPolynomial.C c
  | .add l r => values.getD l 0 + values.getD r 0
  | .mul l r => values.getD l 0 * values.getD r 0

structure ArithmeticDAG (n m : ℕ) where
  gates : Array (AuxGate n m)

def ArithmeticDAG.values {n m : ℕ} (D : ArithmeticDAG n m) : Array (Poly n m) :=
  D.gates.foldl (fun values gate => values.push (evalAuxGate values gate)) #[]

def ArithmeticDAG.IsTopological {n m : ℕ} (D : ArithmeticDAG n m)
    (outputs : List ℕ) : Prop :=
  (∀ j, j < D.gates.size →
    (D.gates.getD j (.constant 0)).refsBefore j) ∧
  ∀ o, o ∈ outputs → o < D.gates.size

structure AuxiliaryCircuit (n m : ℕ) where
  dag : ArithmeticDAG n m
  shiftedOutputs : Array ℕ
  quotientOutputs : Array (Array ℕ)

def AuxiliaryCircuit.outputPointers {n m : ℕ} (A : AuxiliaryCircuit n m) : List ℕ :=
  A.shiftedOutputs.toList ++ A.quotientOutputs.toList.flatMap Array.toList

def AuxiliaryCircuit.shiftedValue {n m : ℕ} (A : AuxiliaryCircuit n m) (j : ℕ) : Poly n m :=
  (A.dag.values).getD (A.shiftedOutputs.getD j 0) 0

def AuxiliaryCircuit.quotientValue {n m : ℕ} (A : AuxiliaryCircuit n m)
    (j : ℕ) (i : Fin m) : Poly n m :=
  let row := A.quotientOutputs.getD j #[]
  (A.dag.values).getD (row.getD i.val 0) 0

structure InputBuild (n m : ℕ) where
  gates : Array (AuxGate n m)
  bWires : Array ℕ
  qWires : Array ℕ
  perturbationWires : Array ℕ
  shiftedCertificateWires : Array ℕ

/-- Zero-perturbation tests are construction-time preprocessing and are not
nodes of the arithmetic DAG; inactive quotients reuse the shared zero wire. -/
def buildAuxiliary {n m : ℕ} (b q : Fin m → InputPoly n) (C : Circuit n m) :
    AuxiliaryCircuit n m := Id.run do
  let mut gates := C.gates.map Gate.toAux
  let zeroWire := gates.size
  gates := gates.push (.constant 0)
  let inputs := (List.finRange m).foldl (fun (s : InputBuild n m) i =>
    let bWire := s.gates.size
    let gates := s.gates.push (.inputPolynomial (b i))
    let qWire := gates.size
    let gates := gates.push (.inputPolynomial (q i))
    let productWire := gates.size
    let gates := gates.push (.mul bWire qWire)
    let yWire := gates.size
    let gates := gates.push (.variable (.certificate i))
    let shiftedWire := gates.size
    let gates := gates.push (.add yWire productWire)
    { gates := gates
      bWires := s.bWires.push bWire
      qWires := s.qWires.push qWire
      perturbationWires := s.perturbationWires.push productWire
      shiftedCertificateWires := s.shiftedCertificateWires.push shiftedWire })
    { gates := gates, bWires := #[], qWires := #[],
      perturbationWires := #[], shiftedCertificateWires := #[] }
  let shifted := (List.range C.gates.size).foldl (fun (s : Array (AuxGate n m) × Array ℕ) j =>
    let g := C.gates.getD j (.constant 0)
    match g with
    | .variable (.input i) =>
        let wire := s.1.size
        (s.1.push (.variable (.input i)), s.2.push wire)
    | .variable (.certificate i) =>
        (s.1, s.2.push (inputs.shiftedCertificateWires.getD i.val zeroWire))
    | .constant c =>
        let wire := s.1.size
        (s.1.push (.constant c), s.2.push wire)
    | .add l r =>
        let wire := s.1.size
        (s.1.push (.add (s.2.getD l zeroWire) (s.2.getD r zeroWire)), s.2.push wire)
    | .mul l r =>
        let wire := s.1.size
        (s.1.push (.mul (s.2.getD l zeroWire) (s.2.getD r zeroWire)), s.2.push wire))
    (inputs.gates, #[])
  let quotientState := (List.range C.gates.size).foldl
    (fun (s : Array (AuxGate n m) × Array (Array ℕ)) j =>
      let g := C.gates.getD j (.constant 0)
      let rowState := (List.finRange m).foldl
        (fun (r : Array (AuxGate n m) × Array ℕ) i =>
          match g with
          | .variable (.input _) => (r.1, r.2.push zeroWire)
          | .variable (.certificate k) =>
              if i = k ∧ perturbation b q k ≠ 0 then
                (r.1, r.2.push (inputs.qWires.getD k.val zeroWire))
              else (r.1, r.2.push zeroWire)
          | .constant _ => (r.1, r.2.push zeroWire)
          | .add l rr =>
              let leftRow := s.2.getD l #[]
              let rightRow := s.2.getD rr #[]
              let wire := r.1.size
              (r.1.push (.add (leftRow.getD i.val zeroWire)
                (rightRow.getD i.val zeroWire)), r.2.push wire)
          | .mul l rr =>
              let leftRow := s.2.getD l #[]
              let rightRow := s.2.getD rr #[]
              let leftProduct := r.1.size
              let gates := r.1.push (.mul (shifted.2.getD l zeroWire)
                (rightRow.getD i.val zeroWire))
              let rightProduct := gates.size
              let gates := gates.push (.mul rr (leftRow.getD i.val zeroWire))
              let wire := gates.size
              (gates.push (.add leftProduct rightProduct), r.2.push wire))
        (s.1, #[])
      (rowState.1, s.2.push rowState.2))
    (shifted.1, #[])
  { dag := ⟨quotientState.1⟩
    shiftedOutputs := shifted.2
    quotientOutputs := quotientState.2 }

def MainClaim : Prop :=
  ∀ (n m : ℕ) (b q : Fin m → InputPoly n) (C : Circuit n m),
    C.IsTopological →
      let A := buildAuxiliary b q C
      A.dag.IsTopological A.outputPointers ∧
      (∀ j, j < C.gates.size →
        GateDataInvariant b q ((Circuit.gateData b q C).getD j zeroGateData)) ∧
      GateDataInvariant b q (Circuit.outputData b q C) ∧
      (∀ j, j < C.gates.size →
        ((Circuit.gateData b q C).getD j zeroGateData).original =
          Circuit.originalValue C j) ∧
      (∀ j, j < C.gates.size →
        ((Circuit.gateData b q C).getD j zeroGateData).shifted =
          Circuit.substitutedOriginalValue b q C j) ∧
      (∀ j, j < C.gates.size →
        A.shiftedValue j = ((Circuit.gateData b q C).getD j zeroGateData).shifted) ∧
      (∀ j, j < C.gates.size → ∀ i : Fin m,
        A.quotientValue j i =
          ((Circuit.gateData b q C).getD j zeroGateData).quotients i) ∧
      A.dag.gates.size ≤ 2 * C.gates.size + 5 * m +
        3 * m * C.gates.size + 1

end GateSimultaneousDivisionDegree


