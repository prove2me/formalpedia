-- Prove2me | Definitions.hex_ca.hex_bc.Def_DeGiorgi_Supersolutions_InverseEnergy
-- name    : DeGiorgi_Supersolutions_InverseEnergy
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:13:17.904736+00:00
-- url     : https://prove2.me/theorems/cabc6e64-38a8-5f7b-8c67-31c6fd772534
-- title:
--   Inverse Energy
-- statement:
--   Definitions and structural lemmas for Inverse Energy, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/InverseEnergy.lean

import Definitions.hex_c6.hex_d9.Def_DeGiorgi_Supersolutions_RegularizationSupport
import Definitions.hex_e2.hex_9b.Def_DeGiorgi_Supersolutions_Caccioppoli
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
set_option maxHeartbeats 1000000
end DeGiorgi


