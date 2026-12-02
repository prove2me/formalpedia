-- Prove2me | Definitions.hex_84.hex_d6.Def_DeGiorgi_SobolevSpace_PositivePartPrelude
-- name    : DeGiorgi_SobolevSpace_PositivePartPrelude
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T15:43:32.200212+00:00
-- url     : https://prove2.me/theorems/84d62d5a-235d-5aec-b566-90a0d44234e4
-- title:
--   Positive Part Prelude
-- statement:
--   Definitions and structural lemmas for Positive Part Prelude, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevSpace/PositivePartPrelude.lean

import Definitions.hex_be.hex_8a.Def_DeGiorgi_SobolevSpace_Approximation
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal Convolution Pointwise
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
end DeGiorgi


