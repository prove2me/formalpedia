-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.contDiffAt_unitBallShellFormula
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:13:49.121463+00:00
-- url     : https://prove2.me/submissions/feed3585-3704-44c0-9b13-cc0b2ad1e3a8

import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput
import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Theorems.hex_b6.hex_9b.Thm_DeGiorgi_MemW01p_sub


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
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) {x : E} (hx0 : x ≠ (0 : E)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (unitBallShellFormula (d := d) ψ) x := by
  unfold unitBallShellFormula
  have hnorm : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : E => ‖y‖) x :=
    contDiffAt_norm ℝ hx0
  have hinv : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun y : E => EuclideanGeometry.inversion (0 : E) 1 y) x := by
    simpa using
      (contDiffAt_const.inversion contDiffAt_const contDiffAt_id hx0)
  exact (contDiffAt_const.sub hnorm).mul (hψ.contDiffAt.comp x hinv)
end DeGiorgi.SmoothApproximationInternal
