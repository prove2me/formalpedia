-- Prove2me | Definitions.hex_08.hex_76.Def_P05B_ConditionalKernelCorrection
-- name    : P05B_ConditionalKernelCorrection
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-06T17:01:33.583477+00:00
-- url     : https://prove2.me/theorems/08766558-2023-568b-8fd0-ae38bd57bc69
-- title:
--   Finite Context and Kernel Definitions
-- statement:
--   Defines finite PMFs, stochastic kernels, total variation, joint context/next-symbol laws, context pushforwards, and a context-weighted conditional TV average.
-- source:
--   P05-B research note on approximate finite-memory total-variation bounds.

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

end P05B


