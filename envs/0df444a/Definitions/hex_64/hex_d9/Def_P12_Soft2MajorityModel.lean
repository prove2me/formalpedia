-- Prove2me | Definitions.hex_64.hex_d9.Def_P12_Soft2MajorityModel
-- name    : P12_Soft2MajorityModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T21:57:23.035335+00:00
-- url     : https://prove2.me/theorems/64d99dbe-ad50-529a-80f0-f9246536a792
-- title:
--   Projected minimum costs for hard and naturally weighted soft 2-CNF
-- statement:
--   Each clause contains two signed Boolean literals, possibly repeated. Hard clauses must be satisfied. Each violated soft clause contributes its natural-number weight, counting each list occurrence. A projected cost must be attained by a feasible completion of every input and be no larger than the cost of any such completion. Auxiliary variables are unrestricted. The approximation error is a uniform additive bound in natural numbers, with optional majorant or minorant constraints.
-- source:
--   Historical P13 workbench B/20261208T101800Z/Soft2Majority.lean (SHA-256 fa8b7ddbcc9c8802ba067ff493bca358da4e2f750ae634dbd46d8c88f7a2dba4) and B/20261208T102800Z/Proof.lean (SHA-256 cc7d00a66621c07a40d5ca97a148ee47f03fbf87c45eee1980fc4f7ab649c3cc). The combined proof applies projected majority directly and realizes the three pair costs with explicit clause lists.

import Std

namespace P13Soft2Majority

def maj (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)
def combine {α : Type} (x y z : α → Bool) (i : α) : Bool := maj (x i) (y i) (z i)
def Lit (α : Type) := α × Bool
def Clause (α : Type) := Lit α × Lit α
def eval {α : Type} (x : α → Bool) (l : Lit α) : Bool := x l.1 == l.2
def miss (a b : Bool) : Nat := if a || b then 0 else 1
def penalty {α : Type} (x : α → Bool) (c : Clause α) : Nat :=
  miss (eval x c.1) (eval x c.2)

def cost {α : Type} (cs : List (Clause α × Nat)) (x : α → Bool) : Nat :=
  match cs with
  | [] => 0
  | (c,w)::rest => w * penalty x c + cost rest x

def feasible {α : Type} (hard : List (Clause α)) (x : α → Bool) : Prop :=
  ∀ c ∈ hard, penalty x c = 0

def exactCost {α β : Type} (embed : β → α) (hard : List (Clause α))
    (soft : List (Clause α × Nat)) (g : (β → Bool) → Nat) : Prop :=
  ∀ x, (∃ w : α → Bool, (∀ i, w (embed i) = x i) ∧ feasible hard w ∧ cost soft w = g x) ∧
        ∀ w : α → Bool, (∀ i, w (embed i) = x i) → feasible hard w → g x ≤ cost soft w

abbrev Input := Fin 3 → Bool

def squareGap (x : Input) : Nat :=
  let k := (if x 0 then 1 else 0) + (if x 1 then 1 else 0) + (if x 2 then 1 else 0)
  (k-1)^2 + (1-k)^2

inductive Mode where
  | twoSided | majorant | minorant

def factor : Mode → Nat
  | .twoSided => 4
  | .majorant => 3
  | .minorant => 1

def best : Mode → Nat
  | .twoSided => 3
  | .majorant => 4
  | .minorant => 12

def Fits (m : Mode) (s e : Nat) (g : Input → Nat) : Prop :=
  ∀ x, let t := s * squareGap x
       match m with
       | .twoSided => t ≤ g x + e ∧ g x ≤ t + e
       | .majorant => t ≤ g x ∧ g x ≤ t + e
       | .minorant => g x ≤ t ∧ t ≤ g x + e

def attainable (m : Mode) (s e : Nat) : Prop :=
  ∃ (α : Type) (embed : Fin 3 → α) (hard : List (Clause α))
    (soft : List (Clause α × Nat)) (g : Input → Nat),
    exactCost embed hard soft g ∧ Fits m s e g

def pairClauses (a b : Nat) (i j : Fin 3) : List (Clause (Fin 3) × Nat) :=
  [(((i,true),(j,true)),a), (((i,false),(j,false)),b)]

def clauses (a b : Nat) := pairClauses a b 0 1 ++ pairClauses a b 0 2 ++ pairClauses a b 1 2

def witness : Mode → List (Clause (Fin 3) × Nat)
  | .twoSided => clauses 3 15
  | .majorant => clauses 4 16
  | .minorant => clauses 0 12

structure Statement : Prop where
  majority : ∀ {α β : Type} (embed : β → α) (hard : List (Clause α))
    (soft : List (Clause α × Nat)) (g : (β → Bool) → Nat), exactCost embed hard soft g →
    ∀ x y z, g (combine x y z) ≤ g x + g y + g z
  lower : ∀ (m : Mode) (s e : Nat), attainable m s e → s ≤ factor m * e
  witnesses : ∀ m, exactCost id [] (witness m) (cost (witness m)) ∧
    Fits m 12 (best m) (cost (witness m))
  thresholds : ∀ m e, attainable m 12 e ↔ best m ≤ e

end P13Soft2Majority


