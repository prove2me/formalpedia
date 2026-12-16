-- Prove2me | Definitions.hex_1c.hex_e2.Def_P05BResult
-- name    : P05BResult
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-16T00:04:38.662018+00:00
-- url     : https://prove2.me/theorems/1ce2fb43-65ac-5512-a930-af932946fec4
-- title:
--   Accumulated total variation under approximate finite memory — model
-- statement:
--   Each chain step extends finite histories by a symbol. Equality of joint measures defines the summary conditionals even at zero mass. The index is precisely the accumulated local errors; no common finite-memory assumption is imposed.
-- source:
--   P05, 20261206T132900Z.

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false

namespace P05B

def IsPMF {α : Type} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

def IsKernel {α β : Type} [Fintype β] (K : α → β → ℝ) : Prop :=
  (∀ a b, 0 ≤ K a b) ∧ ∀ a, ∑ b, K a b = 1

noncomputable def tv {α : Type} [Fintype α] (p q : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ a, |p a - q a|

noncomputable def jointLaw {α β : Type} (μ : α → ℝ) (K : α → β → ℝ) :
    α × β → ℝ :=
  fun z => μ z.1 * K z.1 z.2

noncomputable def contextPush {α γ : Type} [Fintype α]
    (p : α → ℝ) (C : α → γ) (c : γ) : ℝ := by
  classical
  exact ∑ h : {h // C h = c}, p h.1

noncomputable def weightedKernelTV {α β : Type} [Fintype α] [Fintype β]
    (μ : α → ℝ) (K L : α → β → ℝ) : ℝ :=
  ∑ a, μ a * tv (K a) (L a)


/-- Exact summary conditionals are imposed by equality of joint measures.
This definition leaves all null contexts unrestricted. -/
def Summary {H C X : Type} [Fintype H] [Fintype X] (p : H → ℝ) (A : H → X → ℝ)
    (c : H → C) (K : C → X → ℝ) :=
  contextPush (jointLaw p A) (fun z => (c z.1,z.2)) = jointLaw (contextPush p c) K

/-- Prefix laws are extended by a new finite alphabet, with a possibly different
summary space and alphabet at each step. The real index accumulates local costs. -/
inductive Chain : {H : Type} → [Fintype H] → (H → ℝ) → (H → ℝ) → ℝ → Prop
  | start {H : Type} [Fintype H] (p : H → ℝ) (hp : IsPMF p) : Chain p p 0
  | step {H C X : Type} [Fintype H] [Fintype C] [Fintype X]
      {p q : H → ℝ} {e : ℝ} (prev : Chain p q e) (c : H → C)
      (A B : H → X → ℝ) (K L : C → X → ℝ)
      (ka : IsKernel A) (kb : IsKernel B) (hk : IsKernel K) (hl : IsKernel L)
      (sp : Summary p A c K) (sq : Summary q B c L) :
      Chain (jointLaw p A) (jointLaw q B)
        (e + weightedKernelTV p A (K ∘ c) + weightedKernelTV q B (L ∘ c) +
        tv (contextPush (jointLaw p A) (fun z => (c z.1,z.2)))
           (contextPush (jointLaw q B) (fun z => (c z.1,z.2))) +
        tv (contextPush p c) (contextPush q c))

def GlobalTVBound := ∀ {H : Type} [Fintype H] (p q : H → ℝ) (e : ℝ), Chain p q e → tv p q ≤ e
end P05B


