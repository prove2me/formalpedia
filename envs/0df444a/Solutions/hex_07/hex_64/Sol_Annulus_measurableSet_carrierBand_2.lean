-- Prove2me | solution 2 for Annulus.measurableSet_carrierBand
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:25:58.656461+00:00
-- url     : https://prove2.me/submissions/eb960a1e-4aaa-44f8-b99c-d9b13ec65452

module
public import Definitions.hex_cd.hex_67.Def_PlanksLean_Overlap_Cells
public import Definitions.hex_f8.hex_7d.Def_PlanksLean_Overlap_Carrier
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
theorem solution (Q : Plank) (σ h : ℝ) : MeasurableSet (carrierBand Q σ h) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold carrierBand; first | fun_prop | continuity | measurability | simp_all | aesop)
