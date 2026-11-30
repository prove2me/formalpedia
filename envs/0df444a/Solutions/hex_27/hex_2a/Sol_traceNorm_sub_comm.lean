-- Prove2me | solution 1 for traceNorm_sub_comm
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T18:34:25.184789+00:00
-- url     : https://prove2.me/submissions/c3cc0273-a815-45ca-a1fd-304855edd113

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E]

theorem solution (A B : E →L[ℂ] E) : traceNorm (A - B) = traceNorm (B - A) := by
  have hneg : ∀ T : E →L[ℂ] E, traceNorm (-T) = traceNorm T := by
    intro T; simp [traceNorm, inner_neg_right]
  rw [← neg_sub A B, hneg]
