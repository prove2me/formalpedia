-- Prove2me | solution 1 for DeGiorgi.oscillation_decay_from_shifted_harnack
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T01:00:49.685162+00:00
-- url     : https://prove2.me/submissions/a9947422-bf28-4d62-9db2-17218705312a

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
namespace DeGiorgi
theorem _root_.solution
    {α M m S i δ : ℝ}
    (hα_nonneg : 0 ≤ α)
    (_hα_le_one : α ≤ 1)
    (hδ_nonneg : 0 ≤ δ)
    (hSi_nonneg : 0 ≤ S - i)
    (hlo : α * (S - m + δ) ≤ i - m + δ)
    (hhi : α * (M - i + δ) ≤ M - S + δ) :
    S - i ≤ (1 - α) * (M - m) + 2 * δ := by
  have hmain : (1 + α) * (S - i) ≤ (1 - α) * (M - m + 2 * δ) := by
    nlinarith
  have hmul : S - i ≤ (1 + α) * (S - i) := by
    nlinarith
  have hright :
      (1 - α) * (M - m + 2 * δ) ≤ (1 - α) * (M - m) + 2 * δ := by
    nlinarith
  exact le_trans hmul (le_trans hmain hright)
end DeGiorgi
