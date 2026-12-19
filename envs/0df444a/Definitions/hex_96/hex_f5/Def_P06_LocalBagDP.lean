-- Prove2me | Definitions.hex_96.hex_f5.Def_P06_LocalBagDP
-- name    : P06_LocalBagDP
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-19T02:34:59.79596+00:00
-- url     : https://prove2.me/theorems/96f523d7-933d-5ab1-aa4c-30907c564e3a
-- title:
--   Finite local-bag incidence tensor dynamic program
-- statement:
--   A finite two-bag nice-tree evaluator with exact ordinary-polynomial semantics at every node and an exact Boolean live-key count.
-- source:
--   Self-contained local-tree/evaluator definition and structural induction, importing the public incidence tensor algebra definition; no private staging-source imports.

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Definitions.hex_69.hex_65.Def_P06_GlobalBagDP

open scoped BigOperators

namespace P06LocalBagDP

open Classical

variable {R : Type*} [CommRing R]

/-- The leaves carry live selector assignments only on their clause bag. -/
def selectorSupported {C : Type*} (bag : Finset C) (s : C → Bool) : Prop :=
  ∀ c, c ∉ bag → s c = false

def zeroTensor {V : Type*} : IncidenceIPS.TensorState (R := R) V :=
  fun _ => 0

inductive LocalTree (C V : Type*) [DecidableEq C] [DecidableEq V] :
    Finset V → Finset C → Type _
  | leaf (Bv : Finset V) (Bc : Finset C) : LocalTree C V Bv Bc
  | introEdge {Bv : Finset V} {Bc : Finset C}
      (child : LocalTree C V Bv Bc) (c : C) (v : V) (useU : Bool)
      (hc : c ∈ Bc) (hv : v ∈ Bv) : LocalTree C V Bv Bc
  | forgetClause {Bv : Finset V} {Bc : Finset C}
      (c : C) (hc : c ∉ Bc)
      (child : LocalTree C V Bv (insert c Bc)) : LocalTree C V Bv Bc
  | forgetVar {Bv : Finset V} {Bc : Finset C}
      (v : V) (hv : v ∉ Bv)
      (child : LocalTree C V (insert v Bv) Bc) : LocalTree C V Bv Bc
  | join {Bv : Finset V} {Bc : Finset C}
      (left right : LocalTree C V Bv Bc) : LocalTree C V Bv Bc

/-- The recursive table uses the global selector and variable types, but is
zero-extended outside the current bags. -/
noncomputable def eval {C V : Type*} [Fintype C] [DecidableEq C]
    [Fintype V] [DecidableEq V] (x z : V → R) :
    {Bv : Finset V} → {Bc : Finset C} →
      LocalTree C V Bv Bc →
        IncidenceIPS.TensorTable (R := R) (C → Bool) V
  | _, _, .leaf Bv Bc => fun s =>
      if selectorSupported Bc s then
        IncidenceIPS.tensorUnit (R := R) else zeroTensor
  | _, _, .introEdge child c v useU _ _ =>
      P06IncidenceTensorTreeDP.introduceEdgeTable z (eval x z child) c v useU
  | _, _, .forgetClause c _ child => fun s =>
      if s c then fun _ => 0 else
        IncidenceIPS.tensorAdd
          (eval x z child (Function.update s c false))
          (eval x z child (Function.update s c true))
  | _, _, .forgetVar v _ child => fun s =>
      P06GlobalBagDP.forgetAt (x v) v (eval x z child s)
  | _, _, .join left right =>
      P06IncidenceTensorTreeDP.joinTensorTables z (eval x z left) (eval x z right)

noncomputable def ordinaryMeaning {C V : Type*} [Fintype C]
    [DecidableEq C] [DecidableEq V] (x : V → R) :
    {Bv : Finset V} → {Bc : Finset C} →
      LocalTree C V Bv Bc → (C → Bool) → R
  | _, _, .leaf _ Bc, s => if selectorSupported Bc s then 1 else 0
  | _, _, .introEdge child c v useU _ _, s =>
      ordinaryMeaning x child s *
        (if s c then if useU then x v else 1 + x v else 1)
  | _, _, .forgetClause c _ child, s =>
      if s c then 0 else
        ordinaryMeaning x child (Function.update s c false) +
          ordinaryMeaning x child (Function.update s c true)
  | _, _, .forgetVar _ _ child, s => ordinaryMeaning x child s
  | _, _, .join left right, s =>
      ordinaryMeaning x left s * ordinaryMeaning x right s

theorem tensorRepresent_zero {V : Type*} [Fintype V] [DecidableEq V]
    (x : V → R) :
    IncidenceIPS.tensorRepresent x (zeroTensor (R := R) (V := V)) = 0 := by
  classical
  simp [IncidenceIPS.tensorRepresent, zeroTensor]

theorem tensorMultiply_zero_left {V : Type*} [Fintype V] [DecidableEq V]
    (z : V → R) (A : IncidenceIPS.TensorState (R := R) V) :
    IncidenceIPS.tensorMultiply z (zeroTensor (R := R)) A = zeroTensor := by
  classical
  funext q
  simp [IncidenceIPS.tensorMultiply, zeroTensor]

theorem tensorMultiply_zero_right {V : Type*} [Fintype V] [DecidableEq V]
    (z : V → R) (A : IncidenceIPS.TensorState (R := R) V) :
    IncidenceIPS.tensorMultiply z A (zeroTensor (R := R)) = zeroTensor := by
  classical
  funext q
  simp [IncidenceIPS.tensorMultiply, zeroTensor]

theorem forgetAt_zero {V : Type*} [DecidableEq V]
    (xv : R) (v : V) :
    P06GlobalBagDP.forgetAt xv v (zeroTensor (R := R)) = zeroTensor := by
  funext q
  simp [P06GlobalBagDP.forgetAt, zeroTensor]

/-- Exact ordinary-polynomial semantics at every local-bag node. -/
theorem eval_represents {C V : Type*} [Fintype C] [DecidableEq C]
    [Fintype V] [DecidableEq V]
    (x z : V → R) (hz : ∀ v, z v = -(x v * x v + x v))
    {Bv : Finset V} {Bc : Finset C} (t : LocalTree C V Bv Bc) :
    ∀ s : C → Bool,
      IncidenceIPS.tensorRepresent x (eval x z t s) = ordinaryMeaning x t s := by
  induction t with
  | leaf Bv Bc =>
      intro s
      by_cases hs : selectorSupported Bc s
      · simp only [eval, ordinaryMeaning, hs, if_pos]
        exact P06IncidenceTensorTreeDP.tensorRepresent_unit x
      · simp only [eval, ordinaryMeaning, hs]
        exact tensorRepresent_zero x
  | introEdge child c v useU hc hv ih =>
      intro s
      rw [eval, ordinaryMeaning,
        P06IncidenceTensorTreeDP.edgeTable_native x z hz
          (eval x z child) s c v useU, ih s]
  | forgetClause c hc child ih =>
      intro s
      by_cases hs : s c = true
      · simp only [eval, ordinaryMeaning, hs, if_pos]
        exact tensorRepresent_zero x
      · have hsc : s c = false := by
          cases h : s c with
          | false => rfl
          | true => exact False.elim (hs h)
        simp only [eval, ordinaryMeaning, hsc, Bool.false_eq_true, if_false]
        rw [P06IncidenceTensorTreeDP.tensorRepresent_add,
          ih (Function.update s c false), ih (Function.update s c true)]
  | forgetVar v hv child ih =>
      intro s
      rw [eval, ordinaryMeaning,
        P06GlobalBagDP.tensorRepresent_forgetAt x v (eval x z child s), ih s]
  | join left right ihl ihr =>
      intro s
      rw [eval, ordinaryMeaning,
        P06IncidenceTensorTreeDP.joinTable_native x z hz
          (eval x z left) (eval x z right) s, ihl s, ihr s]

/-- A Boolean assignment with false values outside a finite bag. -/
def SupportedAssignment {A : Type*} [Fintype A] [DecidableEq A]
    (bag : Finset A) :=
  {f : A → Bool // ∀ a, a ∉ bag → f a = false}

noncomputable instance supportedAssignmentFintype {A : Type*}
    [Fintype A] [DecidableEq A] (bag : Finset A) :
    Fintype (SupportedAssignment bag) :=
  Fintype.ofInjective Subtype.val Subtype.val_injective

private def supportedAssignmentEquiv {A : Type*} [Fintype A]
    [DecidableEq A] (bag : Finset A) :
    SupportedAssignment bag ≃ (↥bag → Bool) where
  toFun f := fun a => f.1 a
  invFun g := ⟨fun a => if h : a ∈ bag then g ⟨a, h⟩ else false,
    by intro a ha; simp [ha]⟩
  left_inv f := by
    apply Subtype.ext
    funext a
    by_cases ha : a ∈ bag
    · simp [ha]
    · simp [ha, f.2 a ha]
  right_inv g := by
    funext a
    simp

theorem supported_assignment_card {A : Type*} [Fintype A]
    [DecidableEq A] (bag : Finset A) :
    Fintype.card (SupportedAssignment bag) = 2 ^ bag.card := by
  classical
  rw [Fintype.card_congr (supportedAssignmentEquiv bag)]
  simp [Fintype.card_fun]

/-- Product of selector and variable assignments supported on their live bags. -/
abbrev SupportedKeys {C V : Type*} [Fintype C] [DecidableEq C]
    [Fintype V] [DecidableEq V] (Bv : Finset V) (Bc : Finset C) :=
  SupportedAssignment Bc × SupportedAssignment Bv

theorem supported_key_count {C V : Type*} [Fintype C] [DecidableEq C]
    [Fintype V] [DecidableEq V] (Bv : Finset V) (Bc : Finset C) :
    Fintype.card (SupportedKeys Bv Bc) = 2 ^ (Bv.card + Bc.card) := by
  classical
  simp [SupportedKeys, Fintype.card_prod, supported_assignment_card,
    Nat.pow_add, Nat.add_comm, mul_comm]

theorem supported_key_count_le {C V : Type*} [Fintype C] [DecidableEq C]
    [Fintype V] [DecidableEq V] (Bv : Finset V) (Bc : Finset C)
    (w : ℕ) (hwidth : Bv.card + Bc.card ≤ w + 1) :
    Fintype.card (SupportedKeys Bv Bc) ≤ 2 ^ (w + 1) := by
  rw [supported_key_count]
  exact Nat.pow_le_pow_right (by omega) hwidth

theorem local_nice_tree_semantics_and_key_count
    {C V : Type*} [Fintype C] [DecidableEq C]
    [Fintype V] [DecidableEq V]
    (x z : V → R) (hz : ∀ v, z v = -(x v * x v + x v))
    {Bv : Finset V} {Bc : Finset C}
    (t : LocalTree C V Bv Bc) :
    (∀ s, IncidenceIPS.tensorRepresent x (eval x z t s) =
      ordinaryMeaning x t s) ∧
      Fintype.card (SupportedKeys Bv Bc) =
        2 ^ (Bv.card + Bc.card) := by
  exact ⟨eval_represents x z hz t, supported_key_count Bv Bc⟩

end P06LocalBagDP


