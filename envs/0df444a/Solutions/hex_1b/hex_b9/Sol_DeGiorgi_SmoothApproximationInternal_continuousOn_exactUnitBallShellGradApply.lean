-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.continuousOn_exactUnitBallShellGradApply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:20:05.857592+00:00
-- url     : https://prove2.me/submissions/58b77cd5-65ee-4177-8a58-db56406e7bd6

import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl
import Theorems.hex_0f.hex_71.Thm_DeGiorgi_SmoothApproximationInternal_contDiffAt_unitBallShellFormula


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
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (i : Fin d) :
    ContinuousOn
      (fun x => (fderiv ℝ (unitBallShellFormula (d := d) ψ) x) (EuclideanSpace.single i 1))
      (unitBallOuterShell (d := d)) := by
  intro x hx
  have hx0 : x ≠ (0 : E) := by
    have : 0 < ‖x‖ := by linarith [hx.1]
    intro hx0
    simpa [hx0] using this.ne'
  exact ((contDiffAt_unitBallShellFormula (d := d) hψ hx0).continuousAt_fderiv
      (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply continuousAt_const |>.continuousWithinAt
end DeGiorgi.SmoothApproximationInternal
