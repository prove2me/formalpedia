-- Prove2me | Definitions.hex_3f.hex_e4.Def_P09_OrTwoCNFModel
-- name    : P09_OrTwoCNFModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T21:55:49.945466+00:00
-- url     : https://prove2.me/theorems/3fe47e30-61e0-519a-8978-51a883d6f9de
-- title:
--   Three-input OR by projecting a violation budget on binary clauses
-- statement:
--   A formula is a finite list of pairs of signed literals on x,y,z and auxiliary variables indexed by any type. A unit is expressible by repeating a literal within a pair. The cost counts violated list entries with multiplicity. Projection existentially chooses the auxiliary assignment subject to a natural-number cost budget.
-- source:
--   Combined P09 six-clause and repeated-unit OR constructions with a majority-closure proof for arbitrary existential projections at zero budget.

import Std

namespace OrTwoCNF

inductive Var (A : Type) where
  | x | y | z | aux (i : A)

/-- The sign is true for a positive literal. -/
abbrev Lit (A : Type) := Var A × Bool
abbrev Clause (A : Type) := Lit A × Lit A
abbrev Formula (A : Type) := List (Clause A)

variable {A : Type}

def assignment (x y z : Bool) (w : A → Bool) : Var A → Bool
  | .x => x
  | .y => y
  | .z => z
  | .aux i => w i

def evalLit (a : Var A → Bool) (l : Lit A) : Bool :=
  if l.2 then a l.1 else !(a l.1)

def evalClause (a : Var A → Bool) (c : Clause A) : Bool :=
  evalLit a c.1 || evalLit a c.2

def penalty (b : Bool) : Nat := if b then 0 else 1

def cost (a : Var A → Bool) : Formula A → Nat
  | [] => 0
  | c :: cs => penalty (evalClause a c) + cost a cs

def projects (F : Formula A) (k : Nat) (x y z : Bool) : Prop :=
  ∃ w : A → Bool, cost (assignment x y z w) F ≤ k

def represents (F : Formula A) (k : Nat) : Prop :=
  ∀ x y z, projects F k x y z ↔ (x || y || z) = true

def maj (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

def closed (F : Formula A) : Prop :=
  ∀ x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃,
    projects F 0 x₁ y₁ z₁ → projects F 0 x₂ y₂ z₂ → projects F 0 x₃ y₃ z₃ →
    projects F 0 (maj x₁ x₂ x₃) (maj y₁ y₂ y₃) (maj z₁ z₂ z₃)

def six : Formula Unit :=
  [((.x,true),(.y,true)), ((.x,true),(.z,true)), ((.y,false),(.z,false)),
   ((.x,false),(.aux (),true)), ((.z,true),(.aux (),false)), ((.y,true),(.aux (),false))]

/-- Each (w ∨ w) is one unit constraint. Its two list occurrences count separately. -/
def eight : Formula Unit :=
  [((.x,true),(.y,true)), ((.y,true),(.z,true)), ((.x,true),(.z,true)),
   ((.aux (),true),(.aux (),true)), ((.aux (),true),(.aux (),true)),
   ((.aux (),false),(.x,false)), ((.aux (),false),(.y,false)), ((.aux (),false),(.z,false))]

def oneCost (F : Formula Unit) (x y z w : Bool) : Nat :=
  cost (assignment x y z (fun _ => w)) F

def best (F : Formula Unit) (x y z : Bool) : Nat :=
  min (oneCost F x y z false) (oneCost F x y z true)

def Statement : Prop :=
  (∀ (A : Type) (F : Formula A), closed F ∧ ¬ represents F 0 ∧
    ∀ k, represents F k → 1 ≤ k) ∧
  (∀ x y z, best six x y z = (if x || y || z then 1 else 2) ∧
    best eight x y z = (if x || y || z then 2 else 3)) ∧
  represents six 1 ∧ represents eight 2

end OrTwoCNF


