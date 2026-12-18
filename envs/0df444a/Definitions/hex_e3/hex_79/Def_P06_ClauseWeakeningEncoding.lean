-- Prove2me | Definitions.hex_e3.hex_79.Def_P06_ClauseWeakeningEncoding
-- name    : P06_ClauseWeakeningEncoding
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T06:59:24.913245+00:00
-- url     : https://prove2.me/theorems/e3799d71-714c-5cd9-b853-f287c3793e98
-- title:
--   Clause weakening with disjoint fresh variables over GF(2)
-- statement:
--   The old and fresh variables occupy the two summands of Fin m ⊕ Fin k. A signed literal has falsifier x for a negative literal and 1+x for a positive literal. A source polynomial has ordinary variable inputs, one old-clause slot and one Boolean-axiom slot per variable. IsClauseLift requires two formal polynomial identities over GF(2): zero after clearing all slots, and the specified target after filling them. WeakeningExactStatement asserts attainment and optimality for the weakened clause.
-- source:
--   P06-06 clause-weakening research record; exact degree of a single clause lift in the Boolean polynomial encoding.

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic

open scoped BigOperators
open MvPolynomial

namespace Definitions.Def_P06WeakeningRepair

noncomputable section

abbrev K := ZMod 2
abbrev Poly (α : Type*) := MvPolynomial α K
abbrev SourceVar (V : Type*) := Sum V (Sum Unit V)

def boolAxiom {V : Type*} (x : V) : Poly V := X x ^ 2 + X x

def falsifier {V : Type*} (positive : Bool) (x : V) : Poly V :=
  if positive then 1 + X x else X x

def oldClauseProduct {m k : ℕ} (positive : Fin m → Bool) :
    Poly (Fin m ⊕ Fin k) :=
  ∏ i : Fin m, falsifier (positive i) (Sum.inl i)

def freshClauseProduct {m k : ℕ} (positive : Fin k → Bool) :
    Poly (Fin m ⊕ Fin k) :=
  ∏ i : Fin k, falsifier (positive i) (Sum.inr i)

def zeroSlots {V : Type*} : SourceVar V → Poly V
  | Sum.inl x => X x
  | Sum.inr _ => 0

def clauseSubstitution {V : Type*} (old : Poly V) : SourceVar V → Poly V
  | Sum.inl x => X x
  | Sum.inr (Sum.inl _) => old
  | Sum.inr (Sum.inr x) => boolAxiom x

def IsClauseLift {V : Type*} (old target : Poly V)
    (S : Poly (SourceVar V)) : Prop :=
  aeval (zeroSlots (V := V)) S = 0 ∧
  aeval (clauseSubstitution old) S = target

def weakeningCandidate {V : Type*} {k : ℕ} (positive : Fin k → Bool)
    (x : Fin k → V) : Poly (SourceVar V) :=
  (X (Sum.inr (Sum.inl ()) : SourceVar V)) *
    ∏ j : Fin k, falsifier (positive j) (Sum.inl (x j))

def WeakeningExactStatement : Prop :=
  ∀ (m k : ℕ) (oldPositive : Fin m → Bool) (newPositive : Fin k → Bool),
    ∃ S : Poly (SourceVar (Fin m ⊕ Fin k)),
      IsClauseLift (oldClauseProduct oldPositive)
        (oldClauseProduct oldPositive * freshClauseProduct newPositive) S ∧
      S.totalDegree = k + 1 ∧
      ∀ T, IsClauseLift (oldClauseProduct oldPositive)
        (oldClauseProduct oldPositive * freshClauseProduct newPositive) T →
        k + 1 ≤ T.totalDegree

def booleanZeroMap {V : Type*} : Sum V V → Poly V :=
  Sum.elim (fun x => (X x : Poly V)) (fun _ => 0)

def booleanMap {V : Type*} : Sum V V → Poly V :=
  Sum.elim (fun x => (X x : Poly V)) boolAxiom

def IsBooleanRepair {V : Type*} (target : Poly V)
    (S : Poly (Sum V V)) : Prop :=
  aeval (booleanZeroMap (V := V)) S = 0 ∧
  aeval (booleanMap (V := V)) S = target

def repairProduct {r : ℕ} {V : Type*}
    (positive : Fin r → Bool) (x : Fin r → V) : Poly V :=
  ∏ j : Fin r, falsifier (positive j) (x j)

def repairCandidate {r : ℕ} {V : Type*} (x₀ : V)
    (positive : Fin r → Bool) (x : Fin r → V) : Poly (Sum V V) :=
  (X (Sum.inr x₀) : Poly (Sum V V)) *
    ∏ j : Fin r, falsifier (positive j) (Sum.inl (x j))

def RepairExactStatement : Prop :=
  ∀ (r : ℕ) (positive : Fin r → Bool),
    ∃ S : Poly (Sum (Option (Fin r)) (Option (Fin r))),
      IsBooleanRepair
        (boolAxiom none * repairProduct positive (fun j => some j)) S ∧
      S.totalDegree = r + 1 ∧
      ∀ T, IsBooleanRepair
        (boolAxiom none * repairProduct positive (fun j => some j)) T →
        r + 1 ≤ T.totalDegree

end

end Definitions.Def_P06WeakeningRepair


