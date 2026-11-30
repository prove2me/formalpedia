-- Prove2me | solution 1 for continuous_compress
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T18:27:18.442132+00:00
-- url     : https://prove2.me/submissions/f6c0a5c3-c033-416c-8ae2-082beed62764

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
  unfold compress
  fun_prop
