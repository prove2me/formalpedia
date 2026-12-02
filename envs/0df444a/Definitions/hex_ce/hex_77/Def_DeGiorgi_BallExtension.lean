-- Prove2me | Definitions.hex_ce.hex_77.Def_DeGiorgi_BallExtension
-- name    : DeGiorgi_BallExtension
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:11:51.704537+00:00
-- url     : https://prove2.me/theorems/ce772569-2a39-5bb3-8c7a-a8310d17ea6d
-- title:
--   Ball Extension
-- statement:
--   Definitions and structural lemmas for Ball Extension, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension.lean

import Definitions.hex_e5.hex_f1.Def_DeGiorgi_BallExtension_SmoothApproximation
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
end DeGiorgi


