-- Prove2me | Definitions.hex_56.hex_b8.Def_Def_AffineFactorsFPTBooleanCorrection
-- name    : Def_AffineFactorsFPTBooleanCorrection
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T14:25:26.419287+00:00
-- url     : https://prove2.me/theorems/56b8cd1c-3f1c-5d9b-b5a6-247c44febbe4
-- title:
--   Explicit affine-factor sums and deterministic shared-DAG Boolean corrections
-- statement:
--   Defines explicit affine forms over F₂, ordered products and sums retaining duplicate factors and empty products, constant-factor normalization for d₀, Boolean-cube zero semantics, division-free shared DAGs, exact formal correction identities, self-delimiting input/output encodings, and a uniform TM2 construction-time and DAG-size bound with the NOTE-217 2^{O(k log log(k+2))} poly(L) parameter dependence. The input includes an n-slot variable header, so L ≥ n even for an empty sum; this accounts for n output coefficients.
-- source:
--   NOTE:217

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.ZMod.Basic
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Nat.Digits.Defs

namespace AffineFactorsFPTBooleanCorrection

open Classical
noncomputable section

abbrev F2 := ZMod 2
abbrev Poly (ι : Type*) := MvPolynomial ι F2

/-- An explicitly listed affine linear form over F₂. -/
structure AffineForm (n : Nat) where
  constant : F2
  coefficients : Fin n → F2

def affinePoly {n : Nat} (l : AffineForm n) : Poly (Fin n) :=
  MvPolynomial.C l.constant +
    ∑ i : Fin n, MvPolynomial.C (l.coefficients i) * MvPolynomial.X i

def affineIsZero {n : Nat} (l : AffineForm n) : Bool :=
  l.constant == 0 && decide (∀ i : Fin n, l.coefficients i = 0)

def affineIsOne {n : Nat} (l : AffineForm n) : Bool :=
  l.constant == 1 && decide (∀ i : Fin n, l.coefficients i = 0)

/-- One explicitly listed product term. The list is ordered and retains repeats;
its empty list denotes the constant-one product. -/
abbrev AffineProduct (n : Nat) := List (AffineForm n)

/-- An explicit sum of affine-factor products. Repeated summands and factors are
retained exactly as listed; the empty sum denotes zero. -/
structure AffineSumInput (n : Nat) where
  terms : List (AffineProduct n)

def productPoly {n : Nat} (factors : AffineProduct n) : Poly (Fin n) :=
  factors.foldl (fun p l => p * affinePoly l) 1

def affineSumPoly {n : Nat} (I : AffineSumInput n) : Poly (Fin n) :=
  I.terms.foldl (fun p factors => p + productPoly factors) 0

/-- Remove only constant-one factors and whole products containing a constant-zero
factor, as in NOTE-217. This retains repeated nonconstant factors and empty products. -/
def normalizedTerms {n : Nat} (I : AffineSumInput n) : List (AffineProduct n) :=
  (I.terms.map (List.filter (fun l => !affineIsOne l))).filter
    (fun factors => !(factors.any affineIsZero))

def activeTermCount {n : Nat} (I : AffineSumInput n) : Nat :=
  (normalizedTerms I).length

def activeFactorCount {n : Nat} (I : AffineSumInput n) : Nat :=
  (normalizedTerms I).foldl (fun z factors => z + factors.length) 0

/-- Maximum number of remaining factors in any summand, with value zero when no
summands remain. -/
def dZero {n : Nat} (I : AffineSumInput n) : Nat :=
  (normalizedTerms I).foldl (fun z factors => max z factors.length) 0

def summandCount {n : Nat} (I : AffineSumInput n) : Nat := I.terms.length

def boolPoint {n : Nat} (a : Fin n → Bool) (i : Fin n) : F2 :=
  if a i then 1 else 0

def BooleanZero {n : Nat} (p : Poly (Fin n)) : Prop :=
  ∀ a : Fin n → Bool, MvPolynomial.eval (boolPoint a) p = 0

/-- Division-free arithmetic DAG with topologically ordered shared gates. -/
inductive Gate (ι : Type*) where
  | input (i : ι)
  | zero
  | one
  | add (left right : Nat)
  | mul (left right : Nat)
  deriving DecidableEq

structure ArithmeticDAG (ι : Type*) where
  gates : List (Gate ι)
  outputs : List Nat
  referencesEarlier : ∀ pos, ∀ hpos : pos < gates.length,
    match gates[pos]? with
    | some (.add a b) => a < pos ∧ b < pos
    | some (.mul a b) => a < pos ∧ b < pos
    | _ => True
  outputsValid : ∀ o ∈ outputs, o < gates.length

def gateValue {ι R : Type*} [Zero R] [One R] [Add R] [Mul R]
    (input : ι → R) (values : List R) : Gate ι → R
  | .input i => input i
  | .zero => 0
  | .one => 1
  | .add a b => values.getD a 0 + values.getD b 0
  | .mul a b => values.getD a 0 * values.getD b 0

def dagValues {ι R : Type*} [Zero R] [One R] [Add R] [Mul R]
    (c : ArithmeticDAG ι) (input : ι → R) : List R :=
  c.gates.foldl (fun values gate => values ++ [gateValue input values gate]) []

def dagOutput {ι R : Type*} [Zero R] [One R] [Add R] [Mul R]
    (c : ArithmeticDAG ι) (input : ι → R) (o : Nat) : R :=
  (dagValues c input).getD o 0

def dagPoly {ι : Type*} (c : ArithmeticDAG ι) (o : Nat) : Poly ι :=
  dagOutput c (fun i => MvPolynomial.X i) o

def dagOutputsPoly {ι : Type*} (c : ArithmeticDAG ι) : List (Poly ι) :=
  c.outputs.map (dagPoly c)

def dagGateCount {ι : Type*} (c : ArithmeticDAG ι) : Nat := c.gates.length

/-- Coefficients are the same shared DAG outputs as the corresponding input
variables; this is a formal polynomial identity, not equality only on the cube. -/
def CorrectionIdentity {n : Nat} (P : Poly (Fin n))
    (Q : ArithmeticDAG (Fin n)) : Prop :=
  Q.outputs.length = n ∧
    P = ∑ i : Fin n,
      (MvPolynomial.X i * MvPolynomial.X i + MvPolynomial.X i) *
        dagPoly Q (Q.outputs.getD i.val 0)

/-- Self-delimiting unary-length/binary-payload encoding of a natural number. -/
def natBits (n : Nat) : List Bool :=
  let digits := (Nat.toDigits 2 n).map (fun c => c == '1')
  List.replicate digits.length true ++ [false] ++ digits

def f2Bit (a : F2) : Bool := a == 1

def affineFormBits {n : Nat} (l : AffineForm n) : List Bool :=
  f2Bit l.constant :: (List.ofFn (fun i : Fin n => f2Bit (l.coefficients i)))

def affineProductBits {n : Nat} (factors : AffineProduct n) : List Bool :=
  natBits factors.length ++ factors.flatMap affineFormBits

def affineSumBits {n : Nat} (I : AffineSumInput n) : List Bool :=
  natBits n ++ List.replicate n false ++
    natBits I.terms.length ++ I.terms.flatMap affineProductBits

abbrev EncodedInputLength {n : Nat} (I : AffineSumInput n) : Nat :=
  (affineSumBits I).length

def variableBits {n : Nat} (i : Fin n) : List Bool :=
  [false] ++ natBits i.val

def gateBits {n : Nat} : Gate (Fin n) → List Bool
  | .input i => [false, false] ++ variableBits i
  | .zero => [false, true, false]
  | .one => [false, true, true]
  | .add a b => [true, false] ++ natBits a ++ natBits b
  | .mul a b => [true, true] ++ natBits a ++ natBits b

def dagBits {n : Nat} (c : ArithmeticDAG (Fin n)) : List Bool :=
  natBits c.gates.length ++ c.gates.flatMap gateBits ++
    natBits c.outputs.length ++ c.outputs.flatMap natBits

def logLogParameter (k : Nat) : Nat :=
  Nat.log2 (Nat.log2 (k + 2) + 1) + 1

/-- A uniform explicit resource envelope of the form
`2^(O(k log log(k+2))) * poly(L)`, with polynomial exponent independent of k. -/
def resourceBound (C k L : Nat) : Nat :=
  2 ^ ((C + 1) * k * logLogParameter k) * (L + 2) ^ (C + 1) * (C + 1)

/-- The target open claim: one deterministic Turing machine constructs a shared,
division-free correction DAG from the explicit affine-factor input. Its output
size and runtime have the same uniform FPT-times-polynomial bound. -/
def FullClaim : Prop :=
  ∃ machine : Turing.TM2ComputableAux Bool Bool, ∃ C : Nat,
    ∀ (n : Nat) (I : AffineSumInput n),
      BooleanZero (affineSumPoly I) →
      ∃ Q : ArithmeticDAG (Fin n),
        CorrectionIdentity (affineSumPoly I) Q ∧
        (if dZero I ≤ 1 then
          ∀ i : Fin n, dagPoly Q (Q.outputs.getD i.val 0) = 0
        else
          ∀ i : Fin n,
            MvPolynomial.totalDegree
              (dagPoly Q (Q.outputs.getD i.val 0)) ≤ dZero I + n - 2) ∧
        (dagBits Q).length ≤ resourceBound C (summandCount I)
          (EncodedInputLength I) ∧
        Nonempty (Turing.TM2OutputsInTime machine.tm
          ((affineSumBits I).map machine.inputAlphabet.invFun)
          (some ((dagBits Q).map machine.outputAlphabet.invFun))
          (resourceBound C (summandCount I) (EncodedInputLength I)))

end
end AffineFactorsFPTBooleanCorrection


