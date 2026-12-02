-- Prove2me | solution 1 for DeGiorgi.measurable_unitBallExtension
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:10:10.36215+00:00
-- url     : https://prove2.me/submissions/68feb09a-14a8-4de3-bb13-376842c1dd6d

import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry
import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput
import Theorems.hex_51.hex_32.Thm_DeGiorgi_MemW01p_smul
import Theorems.hex_b6.hex_9b.Thm_DeGiorgi_MemW01p_sub

section
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d] in
private theorem measurable_unitBallRetraction :
    Measurable (unitBallRetraction (d := d)) := by
  classical
  unfold unitBallRetraction
  refine Measurable.piecewise (measurableSet_le measurable_norm measurable_const) measurable_id ?_
  refine Measurable.piecewise (measurableSet_lt measurable_norm measurable_const) ?_ measurable_const
  exact ((measurable_norm.pow_const 2).inv).smul measurable_id
omit [NeZero d] in
private theorem measurable_unitBallCutoff :
    Measurable (unitBallCutoff (d := d)) := by
  unfold unitBallCutoff
  exact measurable_const.min ((measurable_const.sub measurable_norm).max measurable_const)
end DeGiorgi
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {u : E → ℝ} (hu : Measurable u) :
    Measurable (unitBallExtension (d := d) u) := by
  unfold unitBallExtension
  exact (measurable_unitBallCutoff (d := d)).mul (hu.comp (measurable_unitBallRetraction (d := d)))
end DeGiorgi
