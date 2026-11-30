-- Prove2me | solution 2 for continuous_compress
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:00:00.948934+00:00
-- url     : https://prove2.me/submissions/19b46d7f-9bd9-4621-af93-dc4e872f3d88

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
theorem _root_.solution : Continuous (compress K) := by
  have : compress K = fun A => K.orthogonalProjection ∘L A ∘L K.subtypeL := rfl
  rw [this]
  fun_prop
