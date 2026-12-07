-- Prove2me | solution 2 for LeanPool.CencovPetz.Simplex.continuous_p
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:38:20.21756+00:00
-- url     : https://prove2.me/submissions/c512c423-a0db-456c-9a50-5a627e794d4d

module
public import Definitions.hex_fe.hex_bb.Def_LeanPool_CencovPetz_Simplex
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Definitions.hex_ca.hex_0c.Def_LeanPool_CencovPetz_SimplexTopology
set_option autoImplicit true
@[expose] public section
public section
open LeanPool LeanPool.CencovPetz
open scoped BigOperators
universe u
variable {α : Type u} [Fintype α]
open LeanPool.CencovPetz.Simplex
theorem solution : Continuous fun p : Simplex α => p.p := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
