-- Prove2me | Definitions.hex_a9.hex_f0.Def_FC_Complexity
-- name    : FC_Complexity
-- status  : Definition
-- author  : @LG
-- created : 2026-12-13T00:54:59.880339+00:00
-- url     : https://prove2.me/theorems/a9f04556-a89a-5d0c-af47-ad66450a8115
-- title:
--   Complexity classes P, NP, coNP (formal-conjectures)
-- statement:
--   The formal-conjectures complexity definitions, transplanted verbatim: DecisionProblem (List Bool -> Bool), DecisionComplexityClass (sets thereof), IsPolyTimeWithEncoding and IsPolyTime via Mathlib's Turing.TM2ComputableInPolyTime under canonical BitstringEncoding, and the classes P, NP (polynomial-time verifier with bounded certificates, Arora-Barak Def 2.1), coNP (complements of NP).
-- source:
--   https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/ComplexityClasses.lean

import Mathlib
import Definitions.hex_c3.hex_fc.Def_FC_BitstringEncoding

namespace NPcoNP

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

/-- NP: languages with a polynomial-time verifier and polynomially bounded certificates
(Arora-Barak Definition 2.1). -/
def NP : DecisionComplexityClass :=
  { L | ∃ (p : Polynomial ℕ), ∃ R : (List Bool × List Bool) → Bool,
      IsPolyTime R ∧
      ∀ x, L x ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) }

/-- coNP: decision problems whose complements are in NP. -/
def coNP : DecisionComplexityClass := { L | Lᶜ ∈ NP }

end NPcoNP


