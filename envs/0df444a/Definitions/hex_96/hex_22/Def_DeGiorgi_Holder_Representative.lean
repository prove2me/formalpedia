-- Prove2me | Definitions.hex_96.hex_22.Def_DeGiorgi_Holder_Representative
-- name    : DeGiorgi_Holder_Representative
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T01:01:03.6383+00:00
-- url     : https://prove2.me/theorems/9622d034-aee0-4fb0-8f44-09e016f99557
-- title:
--   Representative
-- statement:
--   Definitions and structural lemmas for Representative, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/Representative.lean

import Definitions.hex_b3.hex_f8.Def_DeGiorgi_Holder_OscillationDecay
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))
noncomputable def moserRepresentative
    (u : E → ℝ) : E → ℝ := by
  classical
  exact fun x =>
    if x ∈ Metric.ball (0 : E) (1 / 2 : ℝ) then
      dyadicBallAverageLimit u x (1 / 4 : ℝ)
    else
      u x
end DeGiorgi


