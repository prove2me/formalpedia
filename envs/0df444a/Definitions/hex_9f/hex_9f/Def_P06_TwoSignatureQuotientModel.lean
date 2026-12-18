-- Prove2me | Definitions.hex_9f.hex_9f.Def_P06_TwoSignatureQuotientModel
-- name    : P06_TwoSignatureQuotientModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T08:57:08.781927+00:00
-- url     : https://prove2.me/theorems/9f9f0055-915a-5eda-becc-0cf514f0d2f3
-- title:
--   Binary-core conflicts and a two-signature 2-CNF quotient
-- statement:
--   A finite list of binary clauses forms a Boolean core and each indexed wide clause is a finite list of literals. A position signature records unary impossibility and incompatibility with positions of the other wide clauses. A faithful Boolean code identifies exactly equal signatures, and the quotient contains unit and binary restrictions on one Boolean bit per wide clause.
-- source:
--   P06 research archive, two-signature quotient result, 2026-12-18; no originality claim.

import Mathlib.Data.Finset.Card

namespace TwoSignatureReduction

abbrev Literal (V : Type*) := V × Bool
def literalValue {V : Type*} (x : V → Bool) (l : Literal V) : Bool :=
  if l.2 then x l.1 else !(x l.1)
def BinaryCoreSat {V : Type*} (h : List (Literal V × Literal V))
    (x : V → Bool) : Prop :=
  ∀ clause, clause ∈ h →
    literalValue x clause.1 = true ∨ literalValue x clause.2 = true
def CoreCompatible {V : Type*} (h : List (Literal V × Literal V))
    (p q : Literal V) : Prop :=
  ∃ x : V → Bool,
    BinaryCoreSat h x ∧ literalValue x p = true ∧ literalValue x q = true
def CoreUnaryPossible {V : Type*} (h : List (Literal V × Literal V))
    (p : Literal V) : Prop :=
  ∃ x : V → Bool, BinaryCoreSat h x ∧ literalValue x p = true
def majorityBool (a b c : Bool) : Bool :=
  (a && b) || (a && c) || (b && c)
def majorityAssignment {V : Type*} (x y z : V → Bool) : V → Bool :=
  fun v => majorityBool (x v) (y v) (z v)
def JointlySatisfiable {V : Type*} (h : List (Literal V × Literal V))
    (S : Finset (Literal V)) : Prop :=
  ∃ x : V → Bool, BinaryCoreSat h x ∧
    ∀ p, p ∈ S → literalValue x p = true
def PositionSignature {V I : Type*}
    (h : List (Literal V × Literal V)) (wide : I → List (Literal V))
    (i : I) (p : Literal V) : Option (I × Literal V) → Prop
  | none => ¬ CoreUnaryPossible h p
  | some (j, q) => j ≠ i ∧ q ∈ wide j ∧ ¬ CoreCompatible h p q
def SignatureFaithfulCode {V I : Type*}
    (h : List (Literal V × Literal V)) (wide : I → List (Literal V))
    (code : I → Literal V → Bool) : Prop :=
  ∀ i p p', p ∈ wide i → p' ∈ wide i →
    (code i p = code i p' ↔
      PositionSignature h wide i p = PositionSignature h wide i p')
def AtMostTwoSignatures {V I : Type*}
    (h : List (Literal V × Literal V)) (wide : I → List (Literal V)) : Prop :=
  ∃ code : I → Literal V → Bool, SignatureFaithfulCode h wide code
def OriginalChoice {I P : Type*} (avail : I → P → Prop)
    (signature : I → P → Bool) (unaryBad : I → P → Prop)
    (pairBad : I → P → I → P → Prop) : Prop :=
  ∃ pick : I → P,
    (∀ i, avail i (pick i) ∧ ¬ unaryBad i (pick i)) ∧
    (∀ i j, i ≠ j → ¬ pairBad i (pick i) j (pick j))
def BinaryQuotientChoice {I P : Type*} (avail : I → P → Prop)
    (signature : I → P → Bool) (unaryBad : I → P → Prop)
    (pairBad : I → P → I → P → Prop) : Prop :=
  ∃ bit : I → Bool,
    (∀ i, ∃ p, avail i p ∧ signature i p = bit i) ∧
    (∀ i p, avail i p → signature i p = bit i → ¬ unaryBad i p) ∧
    (∀ i p j q, i ≠ j → avail i p → signature i p = bit i →
      avail j q → signature j q = bit j → ¬ pairBad i p j q)
def UnaryClassForbidden {V I : Type*}
    (h : List (Literal V × Literal V)) (wide : I → List (Literal V))
    (code : I → Literal V → Bool) (i : I) (b : Bool) : Prop :=
  ¬ ∃ p, p ∈ wide i ∧ code i p = b ∧ CoreUnaryPossible h p
def PairClassForbidden {V I : Type*}
    (h : List (Literal V × Literal V)) (wide : I → List (Literal V))
    (code : I → Literal V → Bool) (i j : I) (b d : Bool) : Prop :=
  ∃ p q, p ∈ wide i ∧ code i p = b ∧
    q ∈ wide j ∧ code j q = d ∧ ¬ CoreCompatible h p q
def Quotient2CNFSat {V I : Type*}
    (h : List (Literal V × Literal V)) (wide : I → List (Literal V))
    (code : I → Literal V → Bool) (bit : I → Bool) : Prop :=
  (∀ i b, UnaryClassForbidden h wide code i b → bit i ≠ b) ∧
  (∀ i j, i ≠ j → ∀ b d,
    PairClassForbidden h wide code i j b d → bit i ≠ b ∨ bit j ≠ d)
def WideFormulaSat {V I : Type*}
    (h : List (Literal V × Literal V)) (wide : I → List (Literal V)) : Prop :=
  ∃ x : V → Bool, BinaryCoreSat h x ∧
    ∀ i, ∃ p, p ∈ wide i ∧ literalValue x p = true

end TwoSignatureReduction


