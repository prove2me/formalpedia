-- Prove2me | solution 1 for DeGiorgi.ae_upper_of_ae_abs_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:59:16.596163+00:00
-- url     : https://prove2.me/submissions/410ccf34-1176-4b2e-9928-04a1e2038a65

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
    (hu_bound : ∀ᵐ z ∂ μ, |u z| ≤ K) :
    ∀ᵐ z ∂ μ, u z ≤ K := by
  filter_upwards [hu_bound] with z hz
  exact (abs_le.mp hz).2
end DeGiorgi
