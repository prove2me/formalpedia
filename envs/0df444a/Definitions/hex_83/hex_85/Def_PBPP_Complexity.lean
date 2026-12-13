-- Prove2me | Definitions.hex_83.hex_85.Def_PBPP_Complexity
-- name    : PBPP_Complexity
-- status  : Definition
-- author  : @LG
-- created : 2026-12-13T01:02:15.903154+00:00
-- url     : https://prove2.me/theorems/8385d2e2-060e-5dcb-aac1-f3896392915d
-- title:
--   Complexity classes P, NP, coNP, BPP (formal-conjectures)
-- statement:
--   The formal-conjectures complexity definitions, transplanted verbatim: DecisionProblem, DecisionComplexityClass, IsPolyTimeWithEncoding/IsPolyTime via Mathlib's Turing.TM2ComputableInPolyTime under canonical BitstringEncoding, and the classes P, NP, coNP, and BPP (polynomial-time relation with success probability >= 2/3 over uniform random strings, Arora-Barak Def 7.4).
-- source:
--   https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/ComplexityClasses.lean

import Mathlib
import Definitions.hex_77.hex_d7.Def_PBPP_BitstringEncoding

namespace PBPP

open Computability Turing Set

/-- The type of decision problems: functions from lists of booleans to booleans. -/
abbrev DecisionProblem := List Bool → Bool

/-- The type of complexity classes: sets of decision problems. -/
abbrev DecisionComplexityClass := Set DecisionProblem

/-- f is computable in polynomial time under the given encodings. -/
def IsPolyTimeWithEncoding {α β Γα Γβ : Type} (ea : Encoding α Γα) (eb : Encoding β Γβ)
    (f : α → β) :=
  Nonempty (TM2ComputableInPolyTime ea.encode eb.encode f)

/-- A function is polynomial-time computable for the canonical Bool-alphabet encodings. -/
def IsPolyTime {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (f : α → β) : Prop :=
  IsPolyTimeWithEncoding (BitstringEncoding.toEncoding (α := α)) (BitstringEncoding.toEncoding (α := β)) f

/-- P: decision problems decidable in polynomial time by a deterministic Turing machine. -/
def P : DecisionComplexityClass := { L | IsPolyTime L }

/-- NP: languages with a polynomial-time verifier and polynomially bounded certificates. -/
def NP : DecisionComplexityClass :=
  { L | ∃ (p : Polynomial ℕ), ∃ R : (List Bool × List Bool) → Bool,
      IsPolyTime R ∧
      ∀ x, L x ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) }

/-- coNP: decision problems whose complements are in NP. -/
def coNP : DecisionComplexityClass := { L | Lᶜ ∈ NP }

/-- BPP: languages decided by a polynomial-time relation with success probability >= 2/3
over uniform random strings of polynomial length (Arora-Barak Definition 7.4). -/
def BPP : DecisionComplexityClass :=
  { L | ∃ (p : Polynomial ℕ), ∃ R : (List Bool × List Bool) → Bool,
      IsPolyTime R ∧
      ∀ x, (2 : ℚ) / 3 ≤
        ((Finset.univ.filter fun r : Fin (p.eval x.length) → Bool =>
          R (x, List.ofFn r) = L x).card : ℚ) / 2 ^ p.eval x.length }

end PBPP


