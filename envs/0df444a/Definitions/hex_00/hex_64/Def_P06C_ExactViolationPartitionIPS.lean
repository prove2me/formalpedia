-- Prove2me | Definitions.hex_00.hex_64.Def_P06C_ExactViolationPartitionIPS
-- name    : P06C_ExactViolationPartitionIPS
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-06T16:02:19.334106+00:00
-- url     : https://prove2.me/theorems/006475fa-6d69-56ed-a7e5-8a16763d2e86
-- title:
--   Standard IPS sources for exact clause-violation partitions
-- statement:
--   Defines finite CNF clauses and their violation indicators, the standard polynomial IPS source ring with input, clause, and Boolean-axiom placeholders, source substitutions, and the weighted source degree assigning inputs weight one, clause placeholders the total degree of their violation indicators, and Boolean axioms weight two.
-- source:
--   P06-C research event P06:v3:20261206T131945Z:01, with the standard IPS source-ring semantics verified independently.

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

set_option autoImplicit false

namespace P06C

open MvPolynomial

abbrev Point (n : ℕ) := Fin n → Bool
abbrev Var (n : ℕ) (J : Type) := Sum (Sum (Fin n) J) (Fin n)

noncomputable def clauseIndicator {n : ℕ} {K : Type} [CommRing K]
    (clause : Finset (Fin n × Bool)) : MvPolynomial (Fin n) K :=
  ∏ ℓ ∈ clause, if ℓ.2 then 1 - X ℓ.1 else X ℓ.1

def violates {n : ℕ} (clause : Finset (Fin n × Bool)) (a : Point n) : Prop :=
  ∀ ℓ ∈ clause, a ℓ.1 ≠ ℓ.2

noncomputable def bitValue {K : Type} [Field K] (b : Bool) : K :=
  if b then 1 else 0

noncomputable def indicatorValue {n : ℕ} {K : Type} [Field K]
    (clause : Finset (Fin n × Bool)) (a : Point n) : K :=
  ∏ ℓ ∈ clause, if a ℓ.1 = ℓ.2 then 0 else 1

def exactViolationPartition {n : ℕ} {J : Type} [Fintype J]
    (clauses : J → Finset (Fin n × Bool)) : Prop :=
  ∀ a : Point n, ∃! j : J, violates (clauses j) a

def wellFormed {n : ℕ} (clause : Finset (Fin n × Bool)) : Prop :=
  ∀ i, ¬((i, true) ∈ clause ∧ (i, false) ∈ clause)

def clauseWidth {n : ℕ} (clause : Finset (Fin n × Bool)) : ℕ := clause.card

def falsifyingPoint {n : ℕ} (clause : Finset (Fin n × Bool)) : Point n :=
  fun i => if (i, true) ∈ clause then false
    else if (i, false) ∈ clause then true else false

abbrev BooleanFunctions (n : ℕ) (K : Type) := Point n → K

noncomputable def constantHom {n : ℕ} {K : Type} [Field K] :
    K →+* BooleanFunctions n K :=
  Pi.ringHom fun _ => RingHom.id K

noncomputable def xValue {n : ℕ} {K : Type} [Field K]
    (i : Fin n) : BooleanFunctions n K :=
  fun a => bitValue (a i)

noncomputable def clauseValue {n : ℕ} {K : Type} [Field K] (J : Type)
    (clauses : J → Finset (Fin n × Bool)) (j : J) : BooleanFunctions n K :=
  fun a => indicatorValue (clauses j) a

noncomputable def sourceZero {n : ℕ} {J K : Type} [Field K] :
    Var n J → BooleanFunctions n K
  | .inl (.inl i) => xValue i
  | .inl (.inr _) => 0
  | .inr _ => 0

noncomputable def sourceSubstitution {n : ℕ} {J K : Type} [Field K]
    (clauses : J → Finset (Fin n × Bool)) : Var n J → BooleanFunctions n K
  | .inl (.inl i) => xValue i
  | .inl (.inr j) => clauseValue J clauses j
  | .inr _ => 0

def isCertificate {n : ℕ} {J K : Type} [Field K]
    (clauses : J → Finset (Fin n × Bool))
    (c : MvPolynomial (Var n J) K) : Prop :=
  MvPolynomial.eval₂ constantHom (sourceZero (n := n) (J := J)) c = 0 ∧
  MvPolynomial.eval₂ constantHom (sourceSubstitution clauses) c = 1

noncomputable def formalSourceZero {n : ℕ} {J K : Type} [Field K] :
    Var n J → MvPolynomial (Fin n) K
  | .inl (.inl i) => X i
  | .inl (.inr _) => 0
  | .inr _ => 0

noncomputable def formalSourceSubstitution {n : ℕ} {J K : Type} [Field K]
    (clauses : J → Finset (Fin n × Bool)) : Var n J → MvPolynomial (Fin n) K
  | .inl (.inl i) => X i
  | .inl (.inr j) => clauseIndicator (K := K) (clauses j)
  | .inr i => X i * X i - X i

def isStandardCertificate {n : ℕ} {J K : Type} [Field K]
    (clauses : J → Finset (Fin n × Bool))
    (c : MvPolynomial (Var n J) K) : Prop :=
  MvPolynomial.eval₂ C (formalSourceZero (n := n) (J := J)) c = 0 ∧
  MvPolynomial.eval₂ C (formalSourceSubstitution clauses) c = 1

def variableWeight {n : ℕ} {J : Type}
    (width : J → ℕ) : Var n J → ℕ
  | .inl (.inl _) => 1
  | .inl (.inr j) => width j
  | .inr _ => 2

def monomialWeight {n : ℕ} {J : Type}
    (width : J → ℕ) (m : Var n J →₀ ℕ) : ℕ :=
  ∑ v ∈ m.support, m v * variableWeight width v

def weightedSourceDegree {n : ℕ} {J K : Type} [Field K]
    (width : J → ℕ) (c : MvPolynomial (Var n J) K) : ℕ :=
  c.support.sup (monomialWeight width)

noncomputable def upperCertificate {n : ℕ} {J K : Type} [Field K] [Fintype J] :
    MvPolynomial (Var n J) K :=
  ∑ j : J, X (.inl (.inr j))


end P06C


