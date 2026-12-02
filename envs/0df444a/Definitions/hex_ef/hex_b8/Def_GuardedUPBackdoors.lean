-- Prove2me | Definitions.hex_ef.hex_b8.Def_GuardedUPBackdoors
-- name    : GuardedUPBackdoors
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-02T15:17:27.297887+00:00
-- url     : https://prove2.me/theorems/efb88cb1-914b-5074-9274-1b5cc7ae0e74
-- title:
--   Gate-first unit propagation for shared guarded binary blocks
-- statement:
--   Let $E$ be a finite CNF over gate variables, and attach each leaf $e_i$ to a binary data block $H_i$. Gate and data variables are disjoint sorts, but different blocks may use the same data variable. Each pair in a block contains two different variables. The full formula has clauses
--
--   $$E\;\cup\;\{\neg e_i\lor u\lor v:(u\lor v)\in H_i\}.$$
--
--   Full propagation takes the least closure under ordinary unit steps, allowing all three conclusions from a guarded clause. Gate-only propagation starts with the gate restriction and a negative leaf for each initially falsified binary clause. Two opposite propagated literals, or a falsified gate clause, are a conflict. These definitions distinguish testing a specified backdoor from optimizing its cardinality.
-- source:
--   Original shared-address guarded 2-CNF study, fixed-selection theorem and contradictory-component criterion, 2 December 2026.

import Mathlib.Data.Finset.Insert
import Mathlib.Logic.Relation

namespace GuardedUPBackdoors
abbrev Lit (V : Type) := V × Bool
def neg {V : Type} (p : Lit V) : Lit V := (p.1, !p.2)
abbrev Block (d : Nat) := List (Lit (Fin d) × Lit (Fin d))
structure Address (g d m : Nat) where
  gates : List (Finset (Lit (Fin g)))
  leaf : Fin m → Fin g
  block : Fin m → Block d
  distinct : ∀ i, ∀ p ∈ block i, p.1.1 ≠ p.2.1

def Holds {V : Type} (a : V → Bool) (l : Lit V) := a l.1 = l.2
def Seeds {V : Type} (B : Finset V) (a : V → Bool) (l : Lit V) := l.1 ∈ B ∧ Holds a l

def Isolates {g d m} (S : Address g d m) := ∀ i, ∃ a : Fin g → Bool,
  (∀ c ∈ S.gates, ∃ l ∈ c, Holds a l) ∧ ∀ j, a (S.leaf j) = decide (j=i)
def UnsatBlocks {g d m} (S : Address g d m) := ∀ i (a : Fin d → Bool),
  ∃ p ∈ S.block i, ¬ Holds a p.1 ∧ ¬ Holds a p.2

def Edge {d} (H : Block d) (a b : Lit (Fin d)) :=
  ∃ p ∈ H, (a=neg p.1 ∧ b=p.2) ∨ (a=neg p.2 ∧ b=p.1)
abbrev Reach {d} (H : Block d) := Relation.ReflTransGen (Edge H)
def Core {d} (H : Block d) (x : Fin d) := Reach H (x,false) (x,true) ∧ Reach H (x,true) (x,false)

/-- Full UP, with gate and data variables in disjoint sorts. The last three rules are exactly
  the three unit conclusions of the ternary clause (not leaf OR first OR second). -/
inductive Full {g d m} (S : Address g d m) (sg : Lit (Fin g) → Prop) (sd : Lit (Fin d) → Prop) :
    Sum (Lit (Fin g)) (Lit (Fin d)) → Prop where
  | gate {l} : sg l → Full S sg sd (.inl l)
  | data {l} : sd l → Full S sg sd (.inr l)
  | unit {c l} : c ∈ S.gates → l ∈ c →
      (∀ x ∈ c, x ≠ l → Full S sg sd (.inl (neg x))) → Full S sg sd (.inl l)
  | off {i p} : p ∈ S.block i → Full S sg sd (.inr (neg p.1)) → Full S sg sd (.inr (neg p.2)) →
      Full S sg sd (.inl (S.leaf i,false))
  | left {i p} : p ∈ S.block i → Full S sg sd (.inl (S.leaf i,true)) → Full S sg sd (.inr (neg p.2)) → Full S sg sd (.inr p.1)
  | right {i p} : p ∈ S.block i → Full S sg sd (.inl (S.leaf i,true)) → Full S sg sd (.inr (neg p.1)) → Full S sg sd (.inr p.2)

/-- Gate CNF alone, augmented by exactly the negative leaves whose data clause was
  already falsified by the initial restriction (no further data propagation). -/
inductive GateOnly {g d m} (S : Address g d m) (sg : Lit (Fin g) → Prop) (sd : Lit (Fin d) → Prop) : Lit (Fin g) → Prop where
  | gate {l} : sg l → GateOnly S sg sd l
  | off {i p} : p ∈ S.block i → sd (neg p.1) → sd (neg p.2) → GateOnly S sg sd (S.leaf i,false)
  | unit {c l} : c ∈ S.gates → l ∈ c →
      (∀ x ∈ c, x ≠ l → GateOnly S sg sd (neg x)) → GateOnly S sg sd l

def GateConflict {g d m} (S : Address g d m) (P : Lit (Fin g) → Prop) :=
  (∃ l, P l ∧ P (neg l)) ∨ ∃ c ∈ S.gates, ∀ l ∈ c, P (neg l)
def FullConflict {g d m} (S : Address g d m) (sg : Lit (Fin g) → Prop) (sd : Lit (Fin d) → Prop) :=
  GateConflict S (fun l => Full S sg sd (.inl l)) ∨ ∃ l, Full S sg sd (.inr l) ∧ Full S sg sd (.inr (neg l))

def Strong {g d m} (S : Address g d m) (G : Finset (Fin g)) (D : Finset (Fin d)) :=
  ∀ a b, FullConflict S (Seeds G a) (Seeds D b)
def Hits {g d m} (S : Address g d m) (D : Finset (Fin d)) := ∀ i, ∃ x ∈ D, Core (S.block i) x
def GateTest {g d m} (S : Address g d m) (G : Finset (Fin g)) (D : Finset (Fin d)) :=
  ∀ a b, let P := GateOnly S (Seeds G a) (Seeds D b)
         GateConflict S P ∨ ∃ i, P (S.leaf i,true)
end GuardedUPBackdoors


