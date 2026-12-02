-- Prove2me | Definitions.hex_e2.hex_9b.Def_DeGiorgi_Supersolutions_Caccioppoli
-- name    : DeGiorgi_Supersolutions_Caccioppoli
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:07:54.262155+00:00
-- url     : https://prove2.me/theorems/e29b9b24-bc44-5e52-a52f-02b5d2648ff7
-- title:
--   Caccioppoli
-- statement:
--   Definitions and structural lemmas for Caccioppoli, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/Caccioppoli.lean

import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
end DeGiorgi


