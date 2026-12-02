-- Prove2me | solution 1 for DeGiorgi.cutoffPrep_affine_map_volume
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:36:30.476328+00:00
-- url     : https://prove2.me/submissions/f3f9f813-aff6-44cd-897c-7f27c5c652d6

import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {x₀ : E} {R : ℝ} (hR : 0 < R) :
    Measure.map (fun z : E => x₀ + R • z) (volume : Measure E) =
      ENNReal.ofReal (|R ^ Module.finrank ℝ E|⁻¹) • (volume : Measure E) := by
  rw [show (fun z : E => x₀ + R • z) = (fun z : E => x₀ + z) ∘ (fun z : E => R • z) from rfl]
  rw [← Measure.map_map (measurable_const_add x₀) (measurable_const_smul R)]
  rw [Measure.map_addHaar_smul volume hR.ne']
  rw [Measure.map_smul, (measurePreserving_add_left volume x₀).map_eq, abs_inv]
end DeGiorgi
