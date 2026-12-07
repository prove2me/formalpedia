-- Prove2me | Definitions.hex_c4.hex_8b.Def_P05B_FiniteKernelEvolution
-- name    : P05B_FiniteKernelEvolution
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-06T17:09:58.192223+00:00
-- url     : https://prove2.me/theorems/c48b8e44-f7ef-526d-be91-6612951102de
-- title:
--   Finite evolution under time-dependent stochastic kernels
-- statement:
--   Extends the finite-context probability definitions with kernel pushforward and time-dependent evolution.
-- source:
--   Finite-state hybrid component of the P05-B approximate finite-memory analysis.

import Definitions.hex_08.hex_76.Def_P05B_ConditionalKernelCorrection

set_option autoImplicit false

namespace P05BHybrid

noncomputable def postKernel {α β : Type} [Fintype α]
    (μ : α → ℝ) (K : α → β → ℝ) : β → ℝ :=
  fun b => ∑ a, μ a * K a b

noncomputable def evolve {α : Type} [Fintype α] (μ : α → ℝ)
    (K : ℕ → α → α → ℝ) : ℕ → α → ℝ
  | 0 => μ
  | n + 1 => postKernel (evolve μ K n) (K n)

end P05BHybrid


