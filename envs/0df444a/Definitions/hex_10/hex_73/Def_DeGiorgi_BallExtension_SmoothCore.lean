-- Prove2me | Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
-- name    : DeGiorgi_BallExtension_SmoothCore
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T16:12:08.65699+00:00
-- url     : https://prove2.me/theorems/1073bbc5-9f6d-59df-b9ed-dabb9dfdf370
-- title:
--   Smooth Core
-- statement:
--   Definitions and structural lemmas for Smooth Core, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/SmoothCore.lean

import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace SmoothApproximationInternal
def sphereOneBlend (ε : ℝ) : E → ℝ :=
  fun x => 1 - myCutoff (0 : E) (1 - ε) (1 + ε) x
def sphereTwoBlend (ε : ℝ) : E → ℝ :=
  fun x => myCutoff (0 : E) (2 - ε) (2 + ε) x
def smoothUnitBallExtensionApprox (ε : ℝ) (ψ : E → ℝ) : E → ℝ :=
  fun x =>
    (1 - sphereOneBlend (d := d) ε x) * ψ x +
      sphereOneBlend (d := d) ε x * sphereTwoBlend (d := d) ε x *
        unitBallShellFormula (d := d) ψ x
def unitBallBadAnnulusOne (ε : ℝ) : Set E :=
  {x : E | 1 - ε < ‖x‖ ∧ ‖x‖ < 1 + ε}
def unitBallBadAnnulusTwo (ε : ℝ) : Set E :=
  {x : E | 2 - ε < ‖x‖ ∧ ‖x‖ < 2 + ε}
end SmoothApproximationInternal
end DeGiorgi


