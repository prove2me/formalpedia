-- Prove2me | Definitions.hex_5e.hex_4c.Def_P06_AffineTreeModel
-- name    : P06_AffineTreeModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T22:18:31.102845+00:00
-- url     : https://prove2.me/theorems/5e4c8b57-564e-5c0e-b913-9d6abbf62e1f
-- title:
--   Adaptive affine tests and ordinary IPS leaf certificates with fresh path slots
-- statement:
--   Work over F₂ with raw variables X, original generator slots Y and native Boolean slots Z for Xᵢ²−Xᵢ. For CNFs the original generators are clause violation products. At a binary node the test L is a bit plus a finite sum of distinct variables. The low child adds one fresh equation slot for U=L, the high child one for U=1−L; both retain all older slots and generators. The edge guard is 1−U. Guard sum is defined recursively as one at a leaf and the weighted sum of the child guard sums at a fork. A budget B requires at every leaf an ordinary polynomial certificate whose semantic total degree in all inputs plus path depth is at most B. It must give zero when all slots vanish and one when all generators, including the path equations, are substituted.
-- source:
--   Formalization of candidate P06:v3:20261218T024545Z:01 (record 2a56be8c, 2026-12-18). The proof eliminates one equation at a time by polynomial divisibility and lifts its affine defect through native Boolean slots.

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Field.ZMod

noncomputable section
namespace AffineIPS
open MvPolynomial

abbrev K := ZMod 2
abbrev P (V : Type) := MvPolynomial V K
abbrev Inputs (V J : Type) := V ⊕ J ⊕ V
abbrev Cert (V J : Type) := P (Inputs V J)
variable {V J : Type}

def native (clauses : J → List (V × Bool)) (j : J) : P V :=
  ((clauses j).map fun l => if l.2 then 1 - X l.1 else X l.1).prod

def plug (f : J → P V) (on : Bool) : Cert V J →ₐ[K] P V :=
  aeval (Sum.elim X (Sum.elim (fun j => if on then f j else 0)
    (fun i => if on then X i ^ 2 - X i else 0)))

def derives (f : J → P V) (target : P V) (depth budget : ℕ) : Prop :=
  ∃ p : Cert V J, p.totalDegree + depth ≤ budget ∧ plug f false p = 0 ∧ plug f true p = target

structure Test (V : Type) where
  bias : Bool
  support : Finset V

def Test.value (q : Test V) : P V :=
  (if q.bias then 1 else 0) + ∑ i ∈ q.support, X i

def Test.eqn (q : Test V) (b : Bool) : P V := if b then 1 - q.value else q.value

def extend (f : J → P V) (u : P V) : Option J → P V := fun i => i.elim u f

inductive Tree (V : Type) where
  | leaf
  | fork (q : Test V) (lo hi : Tree V)

namespace Tree

def guardSum : Tree V → P V
  | leaf => 1
  | fork q l r => (1 - q.eqn false) * l.guardSum + (1 - q.eqn true) * r.guardSum

/-- Each turn adds exactly one fresh equation slot and preserves all existing generators. -/
def leaves : Tree V → {J : Type} → (J → P V) → ℕ → ℕ → Prop
  | leaf, _, f, h, B => derives f 1 h B
  | fork q l r, _, f, h, B =>
      l.leaves (extend f (q.eqn false)) (h + 1) B ∧
      r.leaves (extend f (q.eqn true)) (h + 1) B

end Tree

def Statement : Prop := ∀ {V : Type} (t : Tree V), t.guardSum = 1 ∧
  ∀ {J : Type} (f : J → P V) (B : ℕ), t.leaves f 0 B → derives f 1 0 B

end AffineIPS


