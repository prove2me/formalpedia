-- Prove2me | Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
-- name    : DeGiorgi_Support_MeasureBounds
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T15:44:03.122145+00:00
-- url     : https://prove2.me/theorems/b6799dc8-75d7-58e5-8255-f1968d3d3009
-- title:
--   Measure Bounds
-- statement:
--   Definitions and structural lemmas for Measure Bounds, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Support/MeasureBounds.lean

import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Metric
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
end DeGiorgi


