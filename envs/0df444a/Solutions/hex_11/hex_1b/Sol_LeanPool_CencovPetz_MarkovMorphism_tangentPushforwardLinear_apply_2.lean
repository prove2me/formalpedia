-- Prove2me | solution 2 for LeanPool.CencovPetz.MarkovMorphism.tangentPushforwardLinear_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:09.621299+00:00
-- url     : https://prove2.me/submissions/40766320-d7a4-4e49-a8a7-f97c3423aedc

module
public import Definitions.hex_fe.hex_bb.Def_LeanPool_CencovPetz_Simplex
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.Order
public import Definitions.hex_e6.hex_08.Def_LeanPool_CencovPetz_MarkovMorphism
set_option autoImplicit true
@[expose] public section
public section
open LeanPool LeanPool.CencovPetz
open scoped BigOperators
variable {α β : Type*} [Fintype α] [Fintype β]
open LeanPool.CencovPetz.MarkovMorphism
variable (κ : MarkovMorphism α β)
theorem solution (u : tangentSpace (α := α)) :
    κ.tangentPushforwardLinear u = κ.tangentPushforward u := by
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
  | (try unfold tangentPushforwardLinear; try unfold tangentPushforward; first | rfl | simp_all | ring | omega | grind | aesop)
