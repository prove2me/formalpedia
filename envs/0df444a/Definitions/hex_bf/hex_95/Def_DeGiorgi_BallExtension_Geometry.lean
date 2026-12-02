-- Prove2me | Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry
-- name    : DeGiorgi_BallExtension_Geometry
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T16:02:28.861018+00:00
-- url     : https://prove2.me/theorems/bf950ceb-e962-5672-88e7-e704e44d353f
-- title:
--   Geometry
-- statement:
--   Definitions and structural lemmas for Geometry, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/Geometry.lean

import Definitions.hex_92.hex_e0.Def_DeGiorgi_BallExtension_Core
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
def unitBallOuterShell : Set E := {x : E | 1 < ‖x‖ ∧ ‖x‖ < 2}
def unitBallInnerShell : Set E := {x : E | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1}
end DeGiorgi


