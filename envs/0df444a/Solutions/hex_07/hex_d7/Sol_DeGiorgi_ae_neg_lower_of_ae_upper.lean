-- Prove2me | solution 1 for DeGiorgi.ae_neg_lower_of_ae_upper
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:59:33.185591+00:00
-- url     : https://prove2.me/submissions/a9d4f3dc-b559-4352-babc-f313d0f36fe5

import Definitions.hex_2c.hex_e2.Def_DeGiorgi_Holder_LocalBounds
import Definitions.hex_b3.hex_f8.Def_DeGiorgi_Holder_OscillationDecay

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution {μ : Measure E} {u : E → ℝ} {K : ℝ}
    (hu_upper : ∀ᵐ z ∂ μ, u z ≤ K) :
    ∀ᵐ z ∂ μ, -K ≤ -u z := by
  filter_upwards [hu_upper] with z hz
  linarith
end DeGiorgi
