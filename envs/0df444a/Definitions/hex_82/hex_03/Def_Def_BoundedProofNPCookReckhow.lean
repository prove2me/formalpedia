-- Prove2me | Definitions.hex_82.hex_03.Def_Def_BoundedProofNPCookReckhow
-- name    : Def_BoundedProofNPCookReckhow
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T14:36:32.685138+00:00
-- url     : https://prove2.me/theorems/8203d012-4f01-5b47-a4aa-d4cce5b7f9f1
-- title:
--   Encoded propositional formulas, Cook–Reckhow systems, and unary bounded-proof NP-completeness
-- statement:
--   Def.lean gives propositional syntax with natural-number variables and standard Boolean semantics; a constructor serialization with self-delimiting natural tokens; escaped formula bits followed by a delimiter and a unary proof bound; and rejection of malformed encodings. A CookReckhowSystem includes a total proofMap, a Turing.TM2ComputableAux machine whose TM2OutputsInTime behavior produces its serialized formula under an explicit polynomial time bound, and exact semantic soundness/completeness (tautologies iff outputs). The bounded-proof language requires a decoded instance and an actual proof of length at most its unary bound. IsNP uses polynomially bounded Boolean certificates and a real polynomial-time TM2 verifier. Karp reductions are real polynomial-time TM2-computable maps. This is an open theorem statement, not a submitted proof.
-- source:
--   P08:182; P08:181

import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Computability.Encoding

namespace BoundedProofNPCookReckhow

/-- The propositional syntax; variables are natural-number indexed. -/
inductive Formula where
  | falsum : Formula
  | verum : Formula
  | var : Nat → Formula
  | neg : Formula → Formula
  | conj : Formula → Formula → Formula
  | disj : Formula → Formula → Formula
  deriving DecidableEq, Repr

/-- Standard Boolean semantics for propositional formulas. -/
def evalFormula : Formula → (Nat → Bool) → Bool
  | .falsum, _ => false
  | .verum, _ => true
  | .var n, valuation => valuation n
  | .neg p, valuation => !(evalFormula p valuation)
  | .conj p q, valuation => evalFormula p valuation && evalFormula q valuation
  | .disj p q, valuation => evalFormula p valuation || evalFormula q valuation

def Tautology (p : Formula) : Prop := ∀ valuation, evalFormula p valuation = true

/-- Prefix-free natural token: each binary digit is paired with `true`, and
`false` terminates the token. -/
def encodeNatToken (n : Nat) : List Bool :=
  (Computability.encodeNat n).flatMap (fun b => [true, b]) ++ [false]

def decodeNatToken : List Bool → Option (List Bool × List Bool)
  | [] => none
  | false :: rest => some ([], rest)
  | true :: b :: rest => do
      let (digits, suffix) ← decodeNatToken rest
      pure (b :: digits, suffix)
  | true :: [] => none

/-- Prefix serialization with distinct tags for every constructor. -/
def encodeFormula : Formula → List Bool
  | .falsum => [false, false]
  | .verum => [false, true]
  | .var n => [true, false, false] ++ encodeNatToken n
  | .neg p => [true, false, true] ++ encodeFormula p
  | .conj p q => [true, true, false] ++ encodeFormula p ++ encodeFormula q
  | .disj p q => [true, true, true] ++ encodeFormula p ++ encodeFormula q

def parseFormulaAux : Nat → List Bool → Option (Formula × List Bool)
  | 0, _ => none
  | fuel + 1, false :: false :: rest => some (.falsum, rest)
  | fuel + 1, false :: true :: rest => some (.verum, rest)
  | fuel + 1, true :: false :: false :: rest => do
      let (digits, suffix) ← decodeNatToken rest
      pure (.var (Computability.decodeNat digits), suffix)
  | fuel + 1, true :: false :: true :: rest => do
      let (p, suffix) ← parseFormulaAux fuel rest
      pure (.neg p, suffix)
  | fuel + 1, true :: true :: false :: rest => do
      let (p, rest) ← parseFormulaAux fuel rest
      let (q, suffix) ← parseFormulaAux fuel rest
      pure (.conj p q, suffix)
  | fuel + 1, true :: true :: true :: rest => do
      let (p, rest) ← parseFormulaAux fuel rest
      let (q, suffix) ← parseFormulaAux fuel rest
      pure (.disj p q, suffix)
  | _, _ => none

def decodeFormula (bits : List Bool) : Option Formula := do
  let (p, suffix) ← parseFormulaAux (bits.length + 1) bits
  if suffix.isEmpty then some p else none

/-- Escape every formula-code bit as `(true, bit)` and use the lone `false`
separator before the unary proof bound. -/
def encodeBoundedInput (p : Formula) (L : Nat) : List Bool :=
  ((encodeFormula p).flatMap (fun b => [true, b])) ++ false :: List.replicate L true

def decodeBoundedInput (input : List Bool) : Option (Formula × Nat) := do
  let (formulaBits, suffix) ← decodeNatTokenEscaped input
  let p ← decodeFormula formulaBits
  if suffix.all id then some (p, suffix.length) else none
where
  decodeNatTokenEscaped : List Bool → Option (List Bool × List Bool)
    | [] => none
    | false :: rest => some ([], rest)
    | true :: b :: rest => do
        let (bits, suffix) ← decodeNatTokenEscaped rest
        pure (b :: bits, suffix)
    | true :: [] => none

/-- A genuine TM2 computes the proof-to-formula map in polynomial time. -/
structure CookReckhowSystem where
  proofMap : List Bool → Formula
  machine : Turing.TM2ComputableAux Bool Bool
  degree : Nat
  timeConstant : Nat
  computes : ∀ proof,
    Nonempty (Turing.TM2OutputsInTime machine.tm
      (proof.map machine.inputAlphabet.invFun)
      (some ((encodeFormula (proofMap proof)).map machine.outputAlphabet.invFun))
      (timeConstant * (proof.length + 2) ^ degree + timeConstant))
  exactSoundComplete : ∀ p : Formula,
    Tautology p ↔ ∃ proof, proofMap proof = p

/-- A unary-bounded proof instance accepts exactly valid formula/unary-bound
encodings with a proof of length at most the bound. -/
def BoundedProofLanguage (P : CookReckhowSystem) (input : List Bool) : Prop :=
  ∃ p L, decodeBoundedInput input = some (p, L) ∧
    ∃ proof, proof.length ≤ L ∧ P.proofMap proof = p

/-- Self-delimiting input/witness pair over Boolean strings. -/
def encodeInputWitness (input witness : List Bool) : List Bool :=
  (input.flatMap fun b => [true, b]) ++ false :: witness

/-- NP witnessed by a polynomially bounded certificate and an actual
polynomial-time TM2 verifier, not an unconstrained decision oracle. -/
def IsNP (language : List Bool → Prop) : Prop :=
  ∃ verifier : List Bool → Bool, ∃ machine : Turing.TM2ComputableAux Bool Bool,
    ∃ degree timeConstant witnessDegree witnessConstant : Nat,
      (∀ input certificate,
        Nonempty (Turing.TM2OutputsInTime machine.tm
          ((encodeInputWitness input certificate).map machine.inputAlphabet.invFun)
          (some ([verifier (encodeInputWitness input certificate)].map machine.outputAlphabet.invFun))
          (timeConstant * (encodeInputWitness input certificate).length ^ degree + timeConstant))) ∧
      ∀ input, language input ↔
        ∃ certificate,
          certificate.length ≤ witnessConstant * (input.length + 2) ^ witnessDegree + witnessConstant ∧
          verifier (encodeInputWitness input certificate) = true

/-- Actual polynomial-time Karp map, with correctness on every bitstring,
including malformed encodings (which are no-instances by the language above). -/
def HasKarpReduction (source target : List Bool → Prop) : Prop :=
  ∃ reduction : List Bool → List Bool,
    ∃ machine : Turing.TM2ComputableAux Bool Bool, ∃ degree timeConstant : Nat,
      (∀ input,
        Nonempty (Turing.TM2OutputsInTime machine.tm
          (input.map machine.inputAlphabet.invFun)
          (some ((reduction input).map machine.outputAlphabet.invFun))
          (timeConstant * (input.length + 2) ^ degree + timeConstant))) ∧
      ∀ input, source input ↔ target (reduction input)

/-- One fixed Cook–Reckhow system has an NP-complete unary bounded-proof
language. Both NP membership and hardness use real polynomial-time machines. -/
def FixedSystemBoundedProofNPComplete : Prop :=
  ∃ P : CookReckhowSystem,
    IsNP (BoundedProofLanguage P) ∧
    ∀ language : List Bool → Prop, IsNP language →
      HasKarpReduction language (BoundedProofLanguage P)

end BoundedProofNPCookReckhow


