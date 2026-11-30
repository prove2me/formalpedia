-- Prove2me | solution 1 for Annulus.measurableSet_carrierBand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:23:29.697612+00:00
-- url     : https://prove2.me/submissions/9bd63ca7-0ff0-4765-ae84-6b709b4de1f8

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
namespace Annulus
theorem _root_.solution (Q : Plank) (σ h : ℝ) : MeasurableSet (carrierBand Q σ h) := by
  have hm1 : Measurable fun x : Plane => inner ℝ x (J Q.n) :=
    (continuous_id.inner continuous_const).measurable
  have hm2 : Measurable fun x : Plane => σ * (inner ℝ x Q.n - Q.mid) :=
    (continuous_const.mul ((continuous_id.inner continuous_const).sub continuous_const)).measurable
  exact (measurableSet_le hm1.abs measurable_const).inter
    ((measurableSet_le measurable_const hm2).inter (measurableSet_le hm2 measurable_const))
end Annulus
