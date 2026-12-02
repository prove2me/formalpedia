-- Prove2me | Definitions.hex_c1.hex_89.Def_DeGiorgi_Supersolutions_ForwardIteration_Energy
-- name    : DeGiorgi_Supersolutions_ForwardIteration_Energy
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:14:51.987494+00:00
-- url     : https://prove2.me/theorems/c1894443-f77d-5416-b280-00224401d74a
-- title:
--   Energy
-- statement:
--   Definitions and structural lemmas for Energy, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/ForwardIteration/Energy.lean

import Definitions.hex_a6.hex_d1.Def_DeGiorgi_Supersolutions_ForwardIteration_Basics
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
set_option maxHeartbeats 1000000
end DeGiorgi


