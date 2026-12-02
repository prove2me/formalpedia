-- Prove2me | Definitions.hex_c6.hex_d9.Def_DeGiorgi_Supersolutions_RegularizationSupport
-- name    : DeGiorgi_Supersolutions_RegularizationSupport
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:10:26.697198+00:00
-- url     : https://prove2.me/theorems/c6d94db1-0ce1-5ae7-a62a-38c14836365c
-- title:
--   Regularization Support
-- statement:
--   Definitions and structural lemmas for Regularization Support, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/RegularizationSupport.lean

import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
set_option maxHeartbeats 200000
def superEpsSeq (n : ℕ) : ℝ := (((n : ℝ) + 1) : ℝ)⁻¹
end DeGiorgi


