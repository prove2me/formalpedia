-- Prove2me | Definitions.hex_a5.hex_2b.Def_DeGiorgi_Supersolutions_InverseOneStep
-- name    : DeGiorgi_Supersolutions_InverseOneStep
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:15:26.345752+00:00
-- url     : https://prove2.me/theorems/a52bf279-861b-5817-aead-c34110fbe767
-- title:
--   Inverse One Step
-- statement:
--   Definitions and structural lemmas for Inverse One Step, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/InverseOneStep.lean

import Definitions.hex_ca.hex_bc.Def_DeGiorgi_Supersolutions_InverseEnergy
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
end DeGiorgi


