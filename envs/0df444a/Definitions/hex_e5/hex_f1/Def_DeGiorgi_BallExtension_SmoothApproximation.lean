-- Prove2me | Definitions.hex_e5.hex_f1.Def_DeGiorgi_BallExtension_SmoothApproximation
-- name    : DeGiorgi_BallExtension_SmoothApproximation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:11:22.542569+00:00
-- url     : https://prove2.me/theorems/e5f1d5ff-371e-5ca0-add9-0e15606ea876
-- title:
--   Smooth Approximation
-- statement:
--   Definitions and structural lemmas for Smooth Approximation, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/SmoothApproximation.lean

import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
open SmoothApproximationInternal
abbrev exactUnitBallExtensionGrad (ψ : E → ℝ) : E → E :=
  SmoothApproximationInternal.exactUnitBallExtensionGrad (d := d) ψ
end DeGiorgi


