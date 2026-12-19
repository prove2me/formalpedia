-- Prove2me | Definitions.hex_54.hex_24.Def_P06_GlobalExactFourModel
-- name    : P06_GlobalExactFourModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T19:51:30.315727+00:00
-- url     : https://prove2.me/theorems/5424d33f-ba34-5d8e-84b7-d72a28c902e1
-- title:
--   Minimum fresh-covered exact-four CNF completion with IPS sources
-- statement:
--   Actual positive 3-clauses with three distinct variables, exact per-variable occurrence requirements, fresh-covered clauses, satisfiability extension, and F₂ clause and fresh-Boolean polynomial sources.
-- source:
--   Combine the public maximum old-stub matching and large-fresh slot optimum with explicit actual-clause constructions, all F=0/1/2 cases, a lower bound for arbitrary fresh-covered competitors, and the public inert IPS degree theorem.

import Definitions.hex_a2.hex_d2.Def_P06_ExactFourCompletionModel
import Definitions.hex_04.hex_9f.Def_P06_LargeFreshOptimumModel
import Definitions.hex_20.hex_e4.Def_P06_InertPaddingModel

noncomputable section

namespace SmallFresh

abbrev Family := List (List (Sum Nat Nat))

def ProfileFamily (ds : List Nat) (n count : Nat) (cs : Family) : Prop :=
  cs.length = count ∧
  (∀ c ∈ cs, c.length = 3 ∧ c.Nodup) ∧
  (∀ j, cs.flatten.count (.inr j) = if j < n then 4 else 0) ∧
  (∀ x, cs.flatten.count (.inl x) = ds[x]?.getD 0)

def FreshCovered (n : Nat) (cs : Family) : Prop :=
  ∀ c ∈ cs, ∃ j, j < n ∧ Sum.inr j ∈ c

def extendTrue (old : Nat → Bool) : Sum Nat Nat → Bool :=
  Sum.elim old (fun _ => true)

def SatisfiesPositive (v : Sum Nat Nat → Bool) (cs : Family) : Prop :=
  ∀ c ∈ cs, ∃ x ∈ c, v x = true

def ExtendsAll (cs : Family) : Prop :=
  ∀ old : Nat → Bool, (∀ x, extendTrue old (.inl x) = old x) ∧
    SatisfiesPositive (extendTrue old) cs

def maxCapacity (ds : List Nat) : Nat := min (ds.sum / 2) (ds.sum - ds.max?.getD 0)

def minimumFor (D M : Nat) : Nat :=
  let p := (2 * D - 8) / 3
  if D = 0 then 0
  else if D = 8 ∧ M = 4 then 1
  else if 3 * p + 8 = 2 * D ∧ p ≤ M then 2
  else LargeFreshMinimum D M

def fullMinimum (ds : List Nat) : Nat := minimumFor ds.sum (maxCapacity ds)

def SatEquivalent (cs : Family) : Prop :=
  ∀ original : (Nat → Bool) → Prop,
    (∃ old, original old) ↔
      ∃ assignment : Sum Nat Nat → Bool,
        original (fun i => assignment (.inl i)) ∧ SatisfiesPositive assignment cs

def clausePoly (clause : List (Sum Nat Nat)) : InertIPS.Poly (Sum Nat Nat) :=
  (clause.map fun x => 1 - MvPolynomial.X x).prod

def freshBooleanSource (j : Nat) : InertIPS.Poly (Sum Nat Nat) :=
  MvPolynomial.X (Sum.inr j) ^ 2 - MvPolynomial.X (Sum.inr j)

def addedSources (n : Nat) (cs : Family) :
    Sum (Fin cs.length) (Fin n) → InertIPS.Poly (Sum Nat Nat)
  | .inl i => clausePoly (cs.get i)
  | .inr j => freshBooleanSource j.val

def IPSInvariant (n : Nat) (cs : Family) : Prop :=
  ∀ (I : Type) (old : I → InertIPS.Poly Nat),
    let added := addedSources n cs
    ((∃ C : InertIPS.Poly (Sum Nat I), InertIPS.semanticCert old C) ↔
      ∃ C : InertIPS.Poly (Sum (Sum Nat Nat) (Sum I (Sum (Fin cs.length) (Fin n)))),
        InertIPS.semanticCert (InertIPS.extendedSources old added) C) ∧
    ∀ (hold : ∃ C : InertIPS.Poly (Sum Nat I), InertIPS.semanticCert old C)
      (hnew : ∃ C : InertIPS.Poly (Sum (Sum Nat Nat) (Sum I (Sum (Fin cs.length) (Fin n)))),
        InertIPS.semanticCert (InertIPS.extendedSources old added) C),
      InertIPS.minimumSemanticDegree old hold =
        InertIPS.minimumSemanticDegree (InertIPS.extendedSources old added) hnew

def GlobalStatement : Prop :=
  ∀ ds : List Nat,
    (∃ k cs, ProfileFamily ds (fullMinimum ds) k cs ∧
      FreshCovered (fullMinimum ds) cs ∧ ExtendsAll cs ∧
      SatEquivalent cs ∧ IPSInvariant (fullMinimum ds) cs) ∧
    ∀ g k cs, ProfileFamily ds g k cs → FreshCovered g cs → fullMinimum ds ≤ g

end SmallFresh


