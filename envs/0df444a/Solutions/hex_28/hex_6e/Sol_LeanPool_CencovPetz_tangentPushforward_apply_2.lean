-- Prove2me | solution 2 for LeanPool.CencovPetz.tangentPushforward_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:11.568656+00:00
-- url     : https://prove2.me/submissions/dc9e87e3-e36d-4ad5-8a6f-b6bd99dfee97

module
public import Definitions.hex_fe.hex_bb.Def_LeanPool_CencovPetz_Simplex
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.Order
public import Definitions.hex_ff.hex_93.Def_LeanPool_CencovPetz_SufficientStatistic
set_option autoImplicit true
@[expose] public section
public section
open LeanPool LeanPool.CencovPetz
open scoped BigOperators
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
theorem solution (g : α → β) (u : tangentSpace (α := α)) (b : β) :
    (tangentPushforward (α := α) (β := β) g u : β → ℝ) b = ∑ a with g a = b, ((u : α → ℝ) a) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
