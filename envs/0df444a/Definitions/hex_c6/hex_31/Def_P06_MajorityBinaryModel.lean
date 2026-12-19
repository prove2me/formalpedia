-- Prove2me | Definitions.hex_c6.hex_31.Def_P06_MajorityBinaryModel
-- name    : P06_MajorityBinaryModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T22:14:51.633963+00:00
-- url     : https://prove2.me/theorems/c63182d7-f848-5f11-a653-62db5306ae98
-- title:
--   Boolean majority, projections of arity at most two and canonical binary CNF
-- statement:
--   A Boolean relation on finitely many coordinates is tested against its nullary, unary and binary projections. A clause has two optional signed literals, allowing empty, unit and binary clauses. The canonical finite clause set enumerates the clauses true on every row of the relation, equivalently excluding the missing partial patterns.
-- source:
--   Classical Boolean majority characterization of bijunctive relations. The reconstruction step formalizes the structural lemma in P06:v3:20261218T092545Z:01 by induction on the number of coordinates to be matched.

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option

namespace MajorityBinary

abbrev Row (ι : Type) := ι → Bool
abbrev Rel (ι : Type) := Row ι → Prop

variable {ι : Type}

def maj (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)
def combine (x y z : Row ι) : Row ι := fun i => maj (x i) (y i) (z i)

def Closed (R : Rel ι) : Prop := ∀ x y z, R x → R y → R z → R (combine x y z)

/-- The nullary projection records nonemptiness. Different coordinates or pairs
may have different witnesses. The two indices in a pair may coincide. -/
def Compatible (R : Rel ι) (x : Row ι) : Prop :=
  (∃ y, R y) ∧ (∀ i, ∃ y, R y ∧ y i = x i) ∧
  ∀ i j, ∃ y, R y ∧ y i = x i ∧ y j = x j

def Reconstructs (R : Rel ι) : Prop := ∀ x, R x ↔ Compatible R x

/-- `some (i,b)` is the signed literal xᵢ ≠ b. An absent literal is false. -/
abbrev Slot (ι : Type) := Option (ι × Bool)
abbrev Clause (ι : Type) := Slot ι × Slot ι
abbrev CNF (ι : Type) := Finset (Clause ι)

def lit (x : Row ι) : Slot ι → Bool
  | none => false
  | some (i,b) => x i != b

def eval (x : Row ι) (c : Clause ι) : Bool := lit x c.1 || lit x c.2

def Models (F : CNF ι) (x : Row ι) : Prop := ∀ c ∈ F, eval x c = true

def Definable (R : Rel ι) : Prop := ∃ F : CNF ι, ∀ x, R x ↔ Models F x

/-- Enumerate all empty, unit and binary clauses excluding patterns absent from R. -/
def canonical [Fintype ι] [DecidableEq ι] (R : Rel ι) [DecidablePred R] : CNF ι :=
  Finset.univ.filter fun c => ∀ y, R y → eval y c = true

structure Statement : Prop where
  projections : ∀ {ι : Type} [Fintype ι] (R : Rel ι), Closed R ↔ Reconstructs R
  binary : ∀ {ι : Type} [Fintype ι] (R : Rel ι), Closed R ↔ Definable R
  construction : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (R : Rel ι) [DecidablePred R],
    (∀ x, Models (canonical R) x ↔ Compatible R x) ∧
    (Closed R ↔ ∀ x, R x ↔ Models (canonical R) x)

end MajorityBinary


