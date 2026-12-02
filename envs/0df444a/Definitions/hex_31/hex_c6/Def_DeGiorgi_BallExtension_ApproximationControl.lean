-- Prove2me | Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl
-- name    : DeGiorgi_BallExtension_ApproximationControl
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:10:55.064659+00:00
-- url     : https://prove2.me/theorems/31c633d2-895f-537b-a8a7-4a3886011474
-- title:
--   Approximation Control
-- statement:
--   Definitions and structural lemmas for Approximation Control, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean

import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace SmoothApproximationInternal
def unitBallApproxEps (n : ℕ) : ℝ :=
  ((n : ℝ) + 5)⁻¹
def sphereOneControl : Set E :=
  {x : E | (3 / 4 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 5 / 4}
def sphereTwoControl : Set E :=
  {x : E | (7 / 4 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 9 / 4}
def unitBallBadSet (ε : ℝ) : Set E :=
  unitBallBadAnnulusOne (d := d) ε ∪ unitBallBadAnnulusTwo (d := d) ε
noncomputable def smoothUnitBallExtensionFDerivCandidate (ψ : E → ℝ) (x : E) :
    E →L[ℝ] ℝ := by
  classical
  exact
    if ‖x‖ < 1 then
      fderiv ℝ ψ x
    else if x ∈ unitBallOuterShell (d := d) then
      fderiv ℝ (unitBallShellFormula (d := d) ψ) x
    else
      0
noncomputable def smoothUnitBallExtensionGradCandidate (ψ : E → ℝ) : E → E := by
  classical
  exact fun x =>
    WithLp.toLp 2 fun i =>
      smoothUnitBallExtensionFDerivCandidate (d := d) ψ x (EuclideanSpace.single i 1)
noncomputable def exactUnitBallShellOrZero (ψ : E → ℝ) : E → ℝ := by
  classical
  exact (unitBallOuterShell (d := d)).piecewise (unitBallShellFormula (d := d) ψ) 0
noncomputable def exactUnitBallExtensionModel (ψ : E → ℝ) : E → ℝ := by
  classical
  exact (Metric.closedBall (0 : E) 1).piecewise ψ (exactUnitBallShellOrZero (d := d) ψ)
noncomputable def exactUnitBallShellGradApply (ψ : E → ℝ) (i : Fin d) : E → ℝ := by
  classical
  exact (unitBallOuterShell (d := d)).piecewise
    (fun x => (fderiv ℝ (unitBallShellFormula (d := d) ψ) x) (EuclideanSpace.single i 1))
    0
noncomputable def exactUnitBallExtensionGradApply (ψ : E → ℝ) (i : Fin d) : E → ℝ := by
  classical
  exact (Metric.ball (0 : E) 1).piecewise
    (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single i 1))
    (exactUnitBallShellGradApply (d := d) ψ i)
noncomputable def exactUnitBallExtensionGrad (ψ : E → ℝ) : E → E := by
  classical
  exact fun x => WithLp.toLp 2 fun i => exactUnitBallExtensionGradApply (d := d) ψ i x
def sphereOneRadial (x : E) : E :=
  (‖x‖)⁻¹ • x
def sphereTwoRadial (x : E) : E :=
  (2 / ‖x‖) • x
end SmoothApproximationInternal
end DeGiorgi


