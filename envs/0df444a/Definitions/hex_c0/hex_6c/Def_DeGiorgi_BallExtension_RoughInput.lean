-- Prove2me | Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput
-- name    : DeGiorgi_BallExtension_RoughInput
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T16:06:47.43061+00:00
-- url     : https://prove2.me/theorems/c06c27bc-5b7b-546e-a850-c2b9b9cfe675
-- title:
--   Rough Input
-- statement:
--   Definitions and structural lemmas for Rough Input, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/RoughInput.lean

import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
def smoothUnitBallExtensionGrad (u : E → ℝ) : E → E :=
  fun x => WithLp.toLp 2 fun i =>
    (fderiv ℝ (unitBallExtension (d := d) u) x) (EuclideanSpace.single i 1)
def unitBallShellFormula (u : E → ℝ) : E → ℝ :=
  fun x => (2 - ‖x‖) * u (EuclideanGeometry.inversion (0 : E) 1 x)
abbrev C_unitBallExtensionFun (d : ℕ) [NeZero d] : ℝ≥0∞ :=
  1 + ENNReal.ofReal ((2 : ℝ) ^ (2 * d))
abbrev C_unitBallExtensionGrad (d : ℕ) [NeZero d] (p : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) * (2 : ℝ≥0∞) ^ (p - 1)
end DeGiorgi


