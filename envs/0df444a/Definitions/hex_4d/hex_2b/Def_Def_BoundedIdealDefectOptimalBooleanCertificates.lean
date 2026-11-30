-- Prove2me | Definitions.hex_4d.hex_2b.Def_Def_BoundedIdealDefectOptimalBooleanCertificates
-- name    : Def_BoundedIdealDefectOptimalBooleanCertificates
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T14:29:51.994379+00:00
-- url     : https://prove2.me/theorems/4d2bca08-eb31-5f8f-a70f-e19dd52bdc9d
-- title:
--   F₂ polynomial semantics, shared arithmetic DAGs, and genuine ideal-power promise
-- statement:
--   Def.lean models F₂[x,u], a shared topological DAG, genuine ideal-power membership, both semantic degree bounds, exact correction, M₁ and the boundary cases. It fixes a binary encoding for dimensions, an explicit K list, a,D,e, selected output and input DAG. FullClaim quantifies an actual Turing.TM2ComputableAux Bool Bool and constrains its TM2OutputsInTime output on that encoding, together with the universal degree lower bound for arbitrary coefficients. This is an open theorem statement; no machine implementation or proof is supplied.
-- source:
--   NOTE:112

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.ZMod.Basic
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Data.Fintype.BigOperators
namespace BoundedIdealDefectOptimalBooleanCertificates

open Classical
noncomputable section

abbrev F2 := ZMod 2
abbrev Var (k l : Nat) := Fin k ⊕ Fin l
abbrev Poly (k l : Nat) := MvPolynomial (Var k l) F2

/-- A topologically ordered arithmetic DAG; an input index distinguishes corrected
variables `x` from unrestricted external variables `u`. -/
inductive Gate (k l : Nat) where
  | input (i : Var k l)
  | zero
  | one
  | add (left right : Nat)
  | mul (left right : Nat)
  deriving DecidableEq

structure DAG (k l : Nat) where
  gates : List (Gate k l)
  outputs : List Nat
  referencesEarlier : ∀ pos, ∀ hpos : pos < gates.length,
    match gates[pos]? with
    | some (.add a b) => a < pos ∧ b < pos
    | some (.mul a b) => a < pos ∧ b < pos
    | _ => True
  outputsValid : ∀ o ∈ outputs, o < gates.length

def gateValue {k l : Nat} (input : Var k l → Poly k l)
    (values : List (Poly k l)) : Gate k l → Poly k l
  | .input i => input i
  | .zero => 0
  | .one => 1
  | .add a b => values.getD a 0 + values.getD b 0
  | .mul a b => values.getD a 0 * values.getD b 0

def dagValues {k l : Nat} (c : DAG k l) : List (Poly k l) :=
  c.gates.foldl (fun values gate =>
    values ++ [gateValue (fun i => MvPolynomial.X i) values gate]) []

def dagOutput {k l : Nat} (c : DAG k l) (o : Nat) : Poly k l :=
  (dagValues c).getD o 0

def dagOutputPolys {k l : Nat} (c : DAG k l) : List (Poly k l) :=
  c.outputs.map (dagOutput c)

/-- Number of K-occurrences in the largest supported monomial (not the maximum
single-variable degree). -/
def kDegree {k l : Nat} (K : Finset (Fin k)) (p : Poly k l) : Nat :=
  p.support.sup fun m => (K.sum fun i => m (Sum.inl i))


def xVar (k l : Nat) (i : Fin k) : Var k l := Sum.inl i
def uVar (k l : Nat) (i : Fin l) : Var k l := Sum.inr i
def Bpoly {k l : Nat} (i : Fin k) : Poly k l :=
  MvPolynomial.X (xVar k l i) ^ 2 + MvPolynomial.X (xVar k l i)

def idealK {k l : Nat} (K : Finset (Fin k)) : Ideal (Poly k l) :=
  Ideal.span (↑(K.image (fun i => Bpoly (k := k) (l := l) i)) : Set (Poly k l))

def idealPowerMember {k l : Nat} (K : Finset (Fin k)) (a : Nat)
    (p : Poly k l) : Prop := p ∈ idealK K ^ a

def correctionIdentity {k l : Nat} (P : Poly k l) (Q : DAG k l) : Prop :=
  P = ∑ i : Fin k, Bpoly (k := k) (l := l) i *
    (dagOutputPolys Q).getD i.val 0

def M0 (k m : Nat) : Nat := ∑ j ∈ Finset.range (min k m + 1), Nat.choose k j
def M1 (k m : Nat) : Nat := ∑ j ∈ Finset.range (min k m + 1), 2 ^ j * Nat.choose k j

def inputBounds {k l : Nat} (P : Poly k l) (K : Finset (Fin k))
    (D e : Nat) : Prop := P.totalDegree ≤ D ∧ kDegree K P ≤ e

def componentBounds {k l : Nat} (K : Finset (Fin k)) (D e : Nat)
    (Q : DAG k l) : Prop :=
  Q.outputs.length = k ∧
  (∀ i : Fin k,
    if i ∈ K then
      MvPolynomial.totalDegree ((dagOutputPolys Q).getD i.val 0) ≤ D - 2 ∧
      kDegree K ((dagOutputPolys Q).getD i.val 0) ≤ e - 2
    else (dagOutputPolys Q).getD i.val 0 = 0)

def zeroCoefficients {k l : Nat} (Q : DAG k l) : Prop :=
  Q.outputs.length = k ∧
    ∀ i : Fin k, (dagOutputPolys Q).getD i.val 0 = 0

/-- A self-delimiting binary integer: unary digit-count followed by base-2 digits. -/
def natBits (n : Nat) : List Bool :=
  let digits := (Nat.toDigits 2 n).map (fun c => c == '1')
  List.replicate digits.length true ++ [false] ++ digits

def variableBits {k l : Nat} : Var k l → List Bool
  | Sum.inl i => [false] ++ natBits i.val
  | Sum.inr i => [true] ++ natBits i.val

def gateBits {k l : Nat} : Gate k l → List Bool
  | .input v => [false, false] ++ variableBits v
  | .zero => [false, true, false]
  | .one => [false, true, true]
  | .add a b => [true, false] ++ natBits a ++ natBits b
  | .mul a b => [true, true] ++ natBits a ++ natBits b

/-- Gate count, ordered gate records, output count, then output references. -/
def dagBits {k l : Nat} (c : DAG k l) : List Bool :=
  natBits c.gates.length ++ c.gates.flatMap gateBits ++
    natBits c.outputs.length ++ c.outputs.flatMap natBits

def finsetBits {k : Nat} (K : Finset (Fin k)) : List Bool :=
  natBits K.card ++ K.toList.flatMap (fun i => natBits i.val)

/-- Fixed input encoding: dimensions, sorted K, a,D,e, selected output index,
then the complete input DAG. -/
def instanceBits {k l : Nat} (K : Finset (Fin k)) (a D e o : Nat)
    (Pdag : DAG k l) : List Bool :=
  natBits k ++ natBits l ++ finsetBits K ++ natBits a ++ natBits D ++ natBits e ++
    natBits o ++ dagBits Pdag

def activeM1 (k a e : Nat) : Nat :=
  if e < 2 * a then 1 else M1 k (e - 2 * a)

def requiredGateBound (k e s n M : Nat) : Nat :=
  (k + 1) * (e + 1) ^ 2 * (s + n + 1) * M + n

def requiredPolyBound (s n e M C : Nat) : Nat :=
  C * (s + n + e + 2) ^ C * M


/-- The open claim names an actual deterministic Turing machine, with a fixed
binary input/output protocol. It does not hide the construction in a function
oracle or assert an already implemented builder. -/
def FullClaim : Prop :=
  ∃ machine : Turing.TM2ComputableAux Bool Bool, ∃ C : Nat,
    ∀ (k l : Nat) (Pdag : DAG k l) (o : Nat) (K : Finset (Fin k))
      (a D e : Nat),
      o ∈ Pdag.outputs → 1 ≤ a →
      inputBounds (dagOutput Pdag o) K D e →
      idealPowerMember K a (dagOutput Pdag o) →
      ∃ Q : DAG k l,
        (if e < 2 * a then
          dagOutput Pdag o = 0 ∧ zeroCoefficients Q
        else
          correctionIdentity (dagOutput Pdag o) Q ∧
          componentBounds K D e Q) ∧
        Q.gates.length ≤ C *
          requiredGateBound K.card e Pdag.gates.length (k + l) (activeM1 K.card a e) ∧
        (dagBits Q).length ≤
          requiredPolyBound Pdag.gates.length (k + l) e (activeM1 K.card a e) C ∧
        (if e < 2 * a then True else
          (dagOutput Pdag o ≠ 0 ∧ (dagOutput Pdag o).totalDegree = D) →
            ∀ R : Fin k → Poly k l,
              dagOutput Pdag o = (∑ i : Fin k, Bpoly (k := k) (l := l) i * R i) →
                ∃ i : Fin k, D - 2 ≤ (R i).totalDegree) ∧
        Nonempty (Turing.TM2OutputsInTime machine.tm
          ((instanceBits K a D e o Pdag).map machine.inputAlphabet.invFun)
          (some ((dagBits Q).map machine.outputAlphabet.invFun))
          (requiredPolyBound Pdag.gates.length (k + l) e
            (activeM1 K.card a e) C + (instanceBits K a D e o Pdag).length))

end
end BoundedIdealDefectOptimalBooleanCertificates


