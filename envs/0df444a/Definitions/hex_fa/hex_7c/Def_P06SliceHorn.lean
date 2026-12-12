-- Prove2me | Definitions.hex_fa.hex_7c.Def_P06SliceHorn
-- name    : P06SliceHorn
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-12T19:10:13.32182+00:00
-- url     : https://prove2.me/theorems/fa7c2fd3-a5b4-54a8-a375-fd792f87dd6a
-- title:
--   Signed clause blocks with independently renamed residual formulas
-- statement:
--   For each of $r$ disjoint variable pairs include all four signed binary clauses. First drop satisfied clauses and assigned literals using the chosen slice. The remaining formula must be Horn after one consistent flip per free variable within that slice. Different slices need not use the same flips. The algebraic model uses the genuine clause falsifiers, Boolean axioms, and raw variables over $\mathbb F_2$.
-- source:
--   P06, independently renamed Horn slices, 12 December 2026, 16:55 UTC: the disjoint four-clause obstruction.

import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.Prod

namespace P06SliceHorn
open MvPolynomial
abbrev Var (r : ℕ) := Fin r × Bool
/-- A signed pair at a block. True means that the literal is positive. -/
abbrev Clause (r : ℕ) := Fin r × Bool × Bool
abbrev Atom (r : ℕ) := (Var r ⊕ Var r) ⊕ Clause r
abbrev Poly (ι : Type) := MvPolynomial ι (ZMod 2)
variable {r : ℕ}

def Holds (v : Var r → Bool) (c : Clause r) : Prop :=
  v (c.1, false) = c.2.1 ∨ v (c.1, true) = c.2.2

def Dropped (S : Finset (Var r)) (b : Var r → Bool) (c : Clause r) : Prop :=
  ((c.1, false) ∈ S ∧ b (c.1, false) = c.2.1) ∨
  ((c.1, true) ∈ S ∧ b (c.1, true) = c.2.2)

/-- A surviving pair is Horn if its two literals are not both free and
    positive after the variable flips. Surviving units and empty clauses are Horn. -/
def HornAfter (S : Finset (Var r)) (b flip : Var r → Bool) : Prop :=
  ∀ c : Clause r, ¬ Dropped S b c →
    ¬ (((c.1, false) ∉ S ∧ c.2.1 ≠ flip (c.1, false)) ∧
       ((c.1, true) ∉ S ∧ c.2.2 ≠ flip (c.1, true)))

def Backdoor (S : Finset (Var r)) : Prop := ∀ b, ∃ flip, HornAfter S b flip

noncomputable def viol (z : Poly (Var r)) (positive : Bool) := if positive then 1 + z else z
noncomputable def evaluateSlot : Atom r → Poly (Var r)
  | .inl (.inl v) => X v
  | .inl (.inr v) => X v ^ 2 + X v
  | .inr (i,s,t) => viol (X (i,false)) s * viol (X (i,true)) t
noncomputable def clearSlot : Atom r → Poly (Var r)
  | .inl (.inl v) => X v
  | _ => 0

def Refutes (r d : ℕ) : Prop := ∃ p : Poly (Atom r),
  p.totalDegree ≤ d ∧ bind₁ clearSlot p = 0 ∧ bind₁ evaluateSlot p = 1
end P06SliceHorn


