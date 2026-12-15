-- Prove2me | Definitions.hex_45.hex_61.Def_P06ChainJoined
-- name    : P06ChainJoined
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-15T01:04:13.07972+00:00
-- url     : https://prove2.me/theorems/45612cab-8f5a-504e-a3cb-84c4113539b7
-- title:
--   Fully transitive chains joined at one sink: exact IPS source-degree model
-- statement:
--   The variables and clause-violation polynomials encode finitely many pairwise disjoint fully transitive chains, one common sink, its negative unit clause and Boolean axioms over F₂. Source-linear certificates use one formal source placeholder per clause or Boolean axiom.
-- source:
--   P06 transitive-chain auxiliary research record, 2026-12-10; independently formalized.

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace BooleanCubeDegree
abbrev K := ZMod 2
abbrev P (σ : Type*) := MvPolynomial σ K
noncomputable def originalZeroImage {α σ : Type*} : α ⊕ σ → P α :=
  Sum.elim MvPolynomial.X (fun _ => 0)
noncomputable def originalFullImage {α σ : Type*} (a : σ → P α) : α ⊕ σ → P α :=
  Sum.elim MvPolynomial.X a
end BooleanCubeDegree

namespace TransitiveChainLower
open MvPolynomial BooleanCubeDegree
open scoped BigOperators
abbrev Var {h : ℕ} (len : Fin h → ℕ) := Option (Σ i : Fin h, Fin (len i))
inductive Slot {h : ℕ} (len : Fin h → ℕ)
  | sink
  | sinkUnit
  | edge (i : Fin h) (j : Fin (len i))
  | boolean (v : Var len)
  deriving DecidableEq

def node {h : ℕ} {len : Fin h → ℕ} (i : Fin h) (j : Fin (len i)) : Var len :=
  some ⟨i, j⟩
noncomputable def sources {h : ℕ} (len : Fin h → ℕ) : Slot len → P (Var len)
  | .sink =>
      (1 + MvPolynomial.X none) *
        ∏ i : Fin h, ∏ j : Fin (len i), MvPolynomial.X (node i j)
  | .sinkUnit => MvPolynomial.X none
  | .edge i j =>
      (1 + MvPolynomial.X (node i j)) *
        ∏ k : Fin (len i),
          if k.val < j.val then MvPolynomial.X (node i k) else 1
  | .boolean v => MvPolynomial.X v ^ 2 + MvPolynomial.X v

def remainingLength {h : ℕ} (len : Fin h → ℕ) (m : Fin h) : ℕ :=
  ∑ i : Fin h, if i = m then 0 else len i
abbrev twoLengths (m : ℕ) : Fin 2 → ℕ := fun _ => m
end TransitiveChainLower

namespace ChainSyntacticDegree
open scoped BigOperators
open TransitiveChainLower BooleanCubeDegree
noncomputable section
abbrev F := ZMod 2
abbrev P (σ : Type*) := MvPolynomial σ F

def slotEquiv {h : ℕ} (len : Fin h → ℕ) :
    Option (Option ((Σ i : Fin h, Fin (len i)) ⊕ Var len)) ≃ Slot len where
  toFun
    | none => .sink
    | some none => .sinkUnit
    | some (some (.inl ⟨i, j⟩)) => .edge i j
    | some (some (.inr v)) => .boolean v
  invFun
    | .sink => none
    | .sinkUnit => some none
    | .edge i j => some (some (.inl ⟨i, j⟩))
    | .boolean v => some (some (.inr v))
  left_inv x := by
    rcases x with _ | (_ | (⟨i, j⟩ | v)) <;> rfl
  right_inv x := by cases x <;> rfl
instance slotFintype {h : ℕ} (len : Fin h → ℕ) : Fintype (Slot len) :=
  Fintype.ofEquiv _ (slotEquiv len)

def linearCertificate {h : ℕ} {len : Fin h → ℕ}
    (c : Slot len → P (Var len)) : P (Var len ⊕ Slot len) :=
  ∑ s : Slot len,
    MvPolynomial.rename (Sum.inl : Var len → Var len ⊕ Slot len) (c s) *
      MvPolynomial.X (Sum.inr s)
end
end ChainSyntacticDegree


