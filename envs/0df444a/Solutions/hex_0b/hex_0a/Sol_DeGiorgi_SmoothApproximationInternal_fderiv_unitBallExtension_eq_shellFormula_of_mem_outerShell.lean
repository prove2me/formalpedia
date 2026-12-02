-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.fderiv_unitBallExtension_eq_shellFormula_of_mem_outerShell
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:17:15.264277+00:00
-- url     : https://prove2.me/submissions/8ae6d428-0db4-4851-8d80-e1ff97c0e093

import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput
import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Theorems.hex_da.hex_00.Thm_DeGiorgi_isOpen_unitBallOuterShell
import Theorems.hex_84.hex_8b.Thm_DeGiorgi_unitBallExtension_eq_shellFormula_of_mem_outerShell


set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
open DeGiorgi.SmoothApproximationInternal
omit [NeZero d]
namespace DeGiorgi.SmoothApproximationInternal
theorem _root_.solution
    {ψ : E → ℝ} {x : E} (hx : x ∈ unitBallOuterShell (d := d)) :
    fderiv ℝ (unitBallExtension (d := d) ψ) x =
      fderiv ℝ (unitBallShellFormula (d := d) ψ) x := by
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [isOpen_unitBallOuterShell (d := d) |>.mem_nhds hx] with y hy
  exact unitBallExtension_eq_shellFormula_of_mem_outerShell (d := d) hy
end DeGiorgi.SmoothApproximationInternal
