-- Prove2me | Definitions.hex_2e.hex_b6.Def_DeGiorgi_Supersolutions_ForwardIteration_OneStep
-- name    : DeGiorgi_Supersolutions_ForwardIteration_OneStep
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:17:34.355808+00:00
-- url     : https://prove2.me/theorems/2eb6e45b-22dd-59e9-b63c-133bb4947968
-- title:
--   One Step
-- statement:
--   Definitions and structural lemmas for One Step, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/ForwardIteration/OneStep.lean

import Definitions.hex_c1.hex_89.Def_DeGiorgi_Supersolutions_ForwardIteration_Energy
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
end DeGiorgi


