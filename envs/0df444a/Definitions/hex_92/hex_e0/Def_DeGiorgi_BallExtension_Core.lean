-- Prove2me | Definitions.hex_92.hex_e0.Def_DeGiorgi_BallExtension_Core
-- name    : DeGiorgi_BallExtension_Core
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T15:56:18.045418+00:00
-- url     : https://prove2.me/theorems/92e03ef5-05b2-516f-9ff7-1139a5fbc631
-- title:
--   Core
-- statement:
--   Definitions and structural lemmas for Core, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/Core.lean

import Definitions.hex_5e.hex_1c.Def_DeGiorgi_SobolevSpace
import Definitions.hex_30.hex_6c.Def_DeGiorgi_UnitBallApproximation
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
def unitBallRetraction (x : E) : E :=
  if ‖x‖ ≤ 1 then
    x
  else if ‖x‖ < 2 then
    (‖x‖ ^ (2 : ℕ))⁻¹ • x
  else
    0
def unitBallCutoff (x : E) : ℝ :=
  min 1 (max (2 - ‖x‖) 0)
def unitBallExtension (u : E → ℝ) (x : E) : ℝ :=
  unitBallCutoff x * u (unitBallRetraction x)
end DeGiorgi


