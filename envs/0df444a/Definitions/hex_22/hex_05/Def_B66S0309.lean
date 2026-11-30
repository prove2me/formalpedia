-- Prove2me | Definitions.hex_22.hex_05.Def_B66S0309
-- name    : B66S0309
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:41:08.364335+00:00
-- url     : https://prove2.me/theorems/220597b5-b33f-5155-a846-03125f5719f1
-- title:
--   Closed directed walks and the log costs of a finite ratio system
-- statement:
--   An internal directed edge retains the original orientation on the prescribed support. Walk costs sum their edge costs. All closed walks, including the length-zero one, are included.
-- source:
--   Formalized research result, inventory entry S03-09.

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace S0309

inductive Walk {V : Type} (E : V → V → Prop) : V → V → Type where
  | nil (v : V) : Walk E v v
  | cons {a b z : V} (edge : E a b) (tail : Walk E b z) : Walk E a z

def vertices {V : Type} {E : V → V → Prop} : {a z : V} → Walk E a z → List V
  | _, _, .nil v => [v]
  | a, _, .cons _ p => a :: vertices p

def cost {V : Type} {E : V → V → Prop} (c : V → V → ℝ) : {a z : V} → Walk E a z → ℝ
  | _, _, .nil _ => 0
  | a, _, .cons (b:=b) _ p => c a b + cost c p

def internal {V : Type} (E : V → V → Prop) (P : V → Prop) : Subtype P → Subtype P → Prop :=
  fun a b => E a.val b.val

def NoNegative {V : Type} (E : V → V → Prop) (c : V → V → ℝ) : Prop :=
  ∀ v (w : Walk E v v), 0 ≤ cost c w

/-- A support is predecessor closed if every edge entering it starts in it. -/
def PredecessorClosed {V : Type} (E : V → V → Prop) (P : V → Prop) : Prop :=
  ∀ ⦃a b⦄, E a b → P b → P a

end S0309


