-- Prove2me | Definitions.hex_a6.hex_d1.Def_DeGiorgi_Supersolutions_ForwardIteration_Basics
-- name    : DeGiorgi_Supersolutions_ForwardIteration_Basics
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:11:42.496173+00:00
-- url     : https://prove2.me/theorems/a6d181c8-2722-57e5-9996-a26c807eca02
-- title:
--   Basics
-- statement:
--   Definitions and structural lemmas for Basics, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/ForwardIteration/Basics.lean

import Definitions.hex_c6.hex_d9.Def_DeGiorgi_Supersolutions_RegularizationSupport
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
noncomputable def superPowerCutoffFwd
    (η u : E → ℝ) (p : ℝ) : E → ℝ :=
  fun x => η x * |u x| ^ (p / 2)
set_option maxHeartbeats 1000000
end DeGiorgi


