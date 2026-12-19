-- Prove2me | Definitions.hex_91.hex_5d.Def_P06_HiddenImplicationModel
-- name    : P06_HiddenImplicationModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T21:55:50.492437+00:00
-- url     : https://prove2.me/theorems/915d31b6-6d51-5a96-9101-c05b53cb1d76
-- title:
--   Visible polynomial multipliers and retained arcs in implication formulas
-- statement:
--   A finite clause list consists of empty clauses, positive or negative units, and directed implications. Over F₂ their violation polynomials are 1, 1−Xᵢ, Xᵢ and Xᵢ(1−Xⱼ). Each occurrence has its own source slot; a further slot for each variable supplies Xᵢ²−Xᵢ. A source-linear certificate is a sum of generators times ordinary polynomials in the specified visible variables, equal to 1 in the full polynomial ring. Keep an existing arc if an endpoint is visible or its reverse also occurs. Reachability uses the reflexive transitive closure of this directed relation.
-- source:
--   Formalization of candidate P06:v3:20261218T052545Z:01 (2026-12-18), using mixed polynomial differences for necessity and a visible-anchor induction for sufficiency.

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Field.ZMod

noncomputable section
namespace HiddenIPS
open MvPolynomial

abbrev K := ZMod 2
abbrev Poly (V : Type) := MvPolynomial V K

inductive Clause (n : ℕ) where
  | empty
  | pos (x : Fin n)
  | neg (x : Fin n)
  | arc (x y : Fin n)
  deriving DecidableEq

variable {n : ℕ}

def edge (x y : Fin n) : Poly (Fin n) := X x * (1 - X y)

def Clause.violation : Clause n → Poly (Fin n)
  | .empty => 1
  | .pos x => 1 - X x
  | .neg x => X x
  | .arc x y => edge x y

structure Formula (n : ℕ) where
  clauses : List (Clause n)
  visible : Set (Fin n)

namespace Formula
variable (G : Formula n)

abbrev Slot := Fin G.clauses.length ⊕ Fin n

def generator : G.Slot → Poly (Fin n)
  | .inl j => (G.clauses.get j).violation
  | .inr x => X x ^ 2 - X x

def certifies : Prop :=
  ∃ c : G.Slot → Poly G.visible,
    (∑ s, rename (Subtype.val : G.visible → Fin n) (c s) * G.generator s) = 1

def keep (x y : Fin n) : Prop :=
  Clause.arc x y ∈ G.clauses ∧ (x ∈ G.visible ∨ y ∈ G.visible ∨ Clause.arc y x ∈ G.clauses)

def reached (y : Fin n) : Prop :=
  ∃ x, Clause.pos x ∈ G.clauses ∧ Relation.ReflTransGen G.keep x y

def conflict : Prop :=
  Clause.empty ∈ G.clauses ∨ ∃ y, G.reached y ∧ Clause.neg y ∈ G.clauses

end Formula

def Statement : Prop := ∀ {n : ℕ} (G : Formula n), G.certifies ↔ G.conflict

end HiddenIPS


