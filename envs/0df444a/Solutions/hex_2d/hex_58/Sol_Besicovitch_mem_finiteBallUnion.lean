-- Prove2me | solution 1 for Besicovitch.mem_finiteBallUnion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:12:35.693842+00:00
-- url     : https://prove2.me/submissions/f1be466f-d017-4b62-aed6-d0330c891542

module
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Definitions.hex_36.hex_0d.Def_Besicovitch_Geometry_BallUnion

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Set
open Besicovitch
variable {X ι : Type*} [PseudoMetricSpace X]
namespace Besicovitch
theorem _root_.solution {support : Finset ι} {center : support → X}
    {radius : support → ℝ} {x : X} :
    x ∈ finiteBallUnion support center radius ↔
      ∃ i : support, x ∈ Metric.ball (center i) (radius i) := by
  simp [finiteBallUnion]
end Besicovitch
