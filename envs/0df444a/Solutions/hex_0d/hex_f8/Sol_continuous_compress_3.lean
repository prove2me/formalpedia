-- Prove2me | solution 3 for continuous_compress
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:07:12.059733+00:00
-- url     : https://prove2.me/submissions/bd02e9d3-71d4-46f1-9491-3a1041a5b239

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (K : Submodule ℂ E) [FiniteDimensional ℂ K]
omit [CompleteSpace E]
theorem solution : Continuous (compress K) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold compress; first | fun_prop | continuity | measurability | simp_all | aesop)
