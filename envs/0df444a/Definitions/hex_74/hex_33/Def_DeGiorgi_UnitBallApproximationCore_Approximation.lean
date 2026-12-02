-- Prove2me | Definitions.hex_74.hex_33.Def_DeGiorgi_UnitBallApproximationCore_Approximation
-- name    : DeGiorgi_UnitBallApproximationCore_Approximation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T15:50:42.594798+00:00
-- url     : https://prove2.me/theorems/7433ad71-b188-5f06-b53f-4740177e18ac
-- title:
--   Approximation
-- statement:
--   Definitions and structural lemmas for Approximation, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/UnitBallApproximationCore/Approximation.lean

import Definitions.hex_76.hex_e6.Def_DeGiorgi_UnitBallApproximationCore_Dilation
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
end DeGiorgi


