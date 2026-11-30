-- Prove2me | Definitions.hex_7a.hex_00.Def_Def_FixedSeedCoveringStrongNP
-- name    : Def_FixedSeedCoveringStrongNP
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T14:22:56.76731+00:00
-- url     : https://prove2.me/theorems/7a002241-81d7-5561-89e6-138434d52bee
-- title:
--   Encoded indivisible-seed allocation and machine-level strong NP-completeness
-- statement:
--   Defines positive rational weights with a common denominator, normalized probability mass, rational miss threshold, deterministic one-or-zero-coordinate choices, and exact integer cross-multiplied coverage inequalities. It supplies explicit binary and unary instance encodings and rejecting decoders, and expresses NP and Karp reductions with actual mathlib polynomial-time finite TM2 machines and polynomial-size witnesses. The target is open; no proof of NP-completeness is supplied.
-- source:
--   P03:320, event P03:v2:20261129T123730Z:01, fixed source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4.

import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Computability.Encoding
import Mathlib.Data.Fintype.BigOperators

namespace FixedSeedCoveringStrongNP

open scoped BigOperators

/-- Explicit rational seed weights have common denominator `denominator`;
    the miss bound is `missNumerator / missDenominator`. -/
structure Instance where
  coordinates : Nat
  denominator : Nat
  missNumerator : Nat
  missDenominator : Nat
  weights : List Nat

def Valid (I : Instance) : Prop :=
  0 < I.denominator ∧ 0 < I.missDenominator ∧
  I.missNumerator ≤ I.missDenominator ∧
  (∀ a ∈ I.weights, 0 < a) ∧ I.weights.sum = I.denominator

/-- A deterministic fixed seed queries at most one coordinate, or does not query.
    No extra randomness is available. -/
def CoveredWeight (I : Instance)
    (strategy : Fin I.weights.length → Option (Fin I.coordinates))
    (j : Fin I.coordinates) : Nat :=
  ∑ i : Fin I.weights.length,
    if strategy i = some j then I.weights.get i else 0

def Feasible (I : Instance) : Prop :=
  ∃ strategy : Fin I.weights.length → Option (Fin I.coordinates),
    ∀ j : Fin I.coordinates,
      CoveredWeight I strategy j * I.missDenominator ≥
        I.denominator * (I.missDenominator - I.missNumerator)

/-- A binary natural is escaped bit by bit and terminated by a single false. -/
def binaryToken (n : Nat) : List Bool :=
  (Computability.encodeNat n).flatMap (fun b => [true, b]) ++ [false]

def unaryToken (n : Nat) : List Bool := List.replicate n true ++ [false]

def instanceFields (I : Instance) : List Nat :=
  [I.coordinates, I.denominator, I.missNumerator, I.missDenominator,
    I.weights.length] ++ I.weights

def binaryEncode (I : Instance) : List Bool :=
  (instanceFields I).flatMap binaryToken

def unaryEncode (I : Instance) : List Bool :=
  (instanceFields I).flatMap unaryToken

def readBinaryToken : List Bool → Option (List Bool × List Bool)
  | [] => none
  | false :: rest => some ([], rest)
  | true :: b :: rest => do
      let (digits, suffix) ← readBinaryToken rest
      pure (b :: digits, suffix)
  | true :: [] => none

def readUnaryToken : List Bool → Option (Nat × List Bool)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => do
      let (n, suffix) ← readUnaryToken rest
      pure (n + 1, suffix)

def readFields : (List Bool → Option (Nat × List Bool)) → Nat → List Bool → Option (List Nat)
  | _, 0, [] => some []
  | _, 0, _ :: _ => none
  | _, _ + 1, [] => some []
  | reader, fuel + 1, input => do
      let (n, rest) ← reader input
      let ns ← readFields reader fuel rest
      pure (n :: ns)

def binaryReader (input : List Bool) : Option (Nat × List Bool) := do
  let (digits, rest) ← readBinaryToken input
  pure (Computability.decodeNat digits, rest)

def fromFields : List Nat → Option Instance
  | M :: den :: missNum :: missDen :: count :: ws =>
      if ws.length = count then some ⟨M, den, missNum, missDen, ws⟩ else none
  | _ => none

def decode (reader : List Bool → Option (Nat × List Bool)) (input : List Bool) : Option Instance := do
  let fields ← readFields reader (input.length + 1) input
  fromFields fields

def BinaryLanguage (input : List Bool) : Prop :=
  ∃ I, decode binaryReader input = some I ∧ Valid I ∧ Feasible I

def UnaryLanguage (input : List Bool) : Prop :=
  ∃ I, decode readUnaryToken input = some I ∧ Valid I ∧ Feasible I

def pairWitness (input witness : List Bool) : List Bool :=
  (input.flatMap fun b => [true, b]) ++ (false :: witness)

def IsNP (language : List Bool → Prop) : Prop :=
  ∃ verifier : List Bool → Bool, ∃ bound : Polynomial Nat,
    Nonempty (Turing.TM2ComputableInPolyTime
      (fun x : List Bool => x) Computability.encodeBool verifier) ∧
    ∀ input, language input ↔
      ∃ witness, witness.length ≤ bound.eval input.length ∧
        verifier (pairWitness input witness) = true

def HasKarpReduction (source target : List Bool → Prop) : Prop :=
  ∃ reduction : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime
      (fun x : List Bool => x) (fun x : List Bool => x) reduction) ∧
    ∀ input, source input ↔ target (reduction input)

def NPComplete (language : List Bool → Prop) : Prop :=
  IsNP language ∧ ∀ source : List Bool → Prop,
    IsNP source → HasKarpReduction source language

/-- Unary encoding of all numeric fields expresses strong NP-completeness. -/
def FullClaim : Prop := NPComplete BinaryLanguage ∧ NPComplete UnaryLanguage

end FixedSeedCoveringStrongNP


