-- Prove2me | Definitions.hex_3f.hex_b8.Def_B66P0501
-- name    : B66P0501
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:41:39.143136+00:00
-- url     : https://prove2.me/theorems/3fb8681b-58a3-5617-93c7-a1e4ca48836e
-- title:
--   Side information and sign-type program
-- statement:
--   Common finite side information, positively separated joint laws, fixed event labelings, and convex mixtures over canonical signed prototypes.
-- source:
--   Formalized research result, inventory entry P05-01.

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Equiv.Fin.Basic

open scoped BigOperators

namespace P0501

abbrev Kind (k : ℕ) := {pn : Fin (k+1) × Fin (k+1) //
  0<pn.1.val ∧ 0<pn.2.val ∧ pn.1.val+pn.2.val≤k}

def signs {k : ℕ} (t : Kind k) := t.val.1.val + t.val.2.val

abbrev Block (k : ℕ) (t : Kind k) :=
  Fin t.val.1.val ⊕ (Fin t.val.2.val ⊕ Fin (k-signs t))

noncomputable def blocks {k : ℕ} (t : Kind k) : Fin k ≃ Block k t := by
  have h := t.property.2.2
  have hc : t.val.1.val+(t.val.2.val+(k-signs t))=k := by unfold signs; omega
  let E : Block k t ≃ Fin (t.val.1.val+(t.val.2.val+(k-signs t))) :=
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
  exact (E.trans (Equiv.cast (congrArg Fin hc))).symm

noncomputable def prototype {k : ℕ} (t : Kind k) (i : Fin k) : ℝ :=
  match blocks t i with
  | .inl _ => 1/(t.val.1.val : ℝ)
  | .inr (.inl _) => -(1/(t.val.2.val : ℝ))
  | .inr (.inr _) => 0

def event {k : ℕ} (A : Finset (Fin k)) (x : Fin k → ℝ) : ℝ := ∑ i∈A,x i

noncomputable def row {k : ℕ} (A : Finset (Fin k)) (x : Fin k → ℝ) : ℝ :=
  (∑ σ : Equiv.Perm (Fin k), |event A (x ∘ σ)|) / Fintype.card (Equiv.Perm (Fin k))

def first (k j : ℕ) : Finset (Fin k) := Finset.univ.filter fun i => i.val<j

noncomputable def mass {k : ℕ} (x : Fin k → ℝ) : ℝ := ∑ i,max (x i) 0

def normalized {k : ℕ} (x : Fin k → ℝ) : Prop := (∑ i,x i)=0 ∧ mass x=1

/-- Joint laws on a common finite side-information/output space. Equal row masses
mean that side information alone does not distinguish the two laws. -/
def feasible (k : ℕ) (bound : ℝ) : Prop :=
  ∃ (r : ℕ) (P Q : Fin r → Fin k → ℝ),
    (∀ z i, 0≤P z i ∧ 0≤Q z i) ∧
    (∑ z,∑ i,P z i)=1 ∧ (∑ z,∑ i,Q z i)=1 ∧
    (∀ z, (∑ i,P z i)=(∑ i,Q z i)) ∧
    let TV := ∑ z,mass (P z-Q z)
    0<TV ∧ ∀ A : Finset (Fin k), (∑ z,|event A (P z-Q z)|)≤bound*TV

/-- One variable per ordered sign type; allowing both orientations only duplicates
some columns. The nontrivial rows have sizes 1 through floor(k/2). -/
def lp (k : ℕ) (bound : ℝ) : Prop :=
  ∃ w : Kind k → ℝ, (∀ t,0≤w t) ∧ (∑ t,w t)=1 ∧
    ∀ j≤k/2, (∑ t,w t*row (first k j) (prototype t))≤bound

end P0501


