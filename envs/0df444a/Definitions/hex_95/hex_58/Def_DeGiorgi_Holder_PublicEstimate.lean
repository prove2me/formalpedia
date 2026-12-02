-- Prove2me | Definitions.hex_95.hex_58.Def_DeGiorgi_Holder_PublicEstimate
-- name    : DeGiorgi_Holder_PublicEstimate
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T01:02:12.078148+00:00
-- url     : https://prove2.me/theorems/95580254-8d08-5e58-aa32-cb10796d6c8f
-- title:
--   Public Estimate
-- statement:
--   Definitions and structural lemmas for Public Estimate, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/PublicEstimate.lean

import Definitions.hex_96.hex_22.Def_DeGiorgi_Holder_Representative
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))
end DeGiorgi


