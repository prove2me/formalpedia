-- Prove2me | Definitions.hex_b3.hex_f8.Def_DeGiorgi_Holder_OscillationDecay
-- name    : DeGiorgi_Holder_OscillationDecay
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:57:07.008484+00:00
-- url     : https://prove2.me/theorems/b3f82077-f17e-50e8-8c0e-7009d5e6495f
-- title:
--   Oscillation Decay
-- statement:
--   Definitions and structural lemmas for Oscillation Decay, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/OscillationDecay.lean

import Definitions.hex_2c.hex_e2.Def_DeGiorgi_Holder_LocalBounds
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))
noncomputable def moserDecayAlpha
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1)) : ℝ :=
  Real.exp (-(C_harnack d * A.1.Λ ^ ((1 : ℝ) / 2)))
end DeGiorgi


