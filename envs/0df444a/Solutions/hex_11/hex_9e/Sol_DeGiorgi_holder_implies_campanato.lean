-- Prove2me | solution 1 for DeGiorgi.holder_implies_campanato
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:33:47.726991+00:00
-- url     : https://prove2.me/submissions/ec2899ab-a670-4ae9-b39c-7c6726901aaf

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_93.hex_46.Def_DeGiorgi_Oscillation_Campanato
import Theorems.hex_a2.hex_0a.Thm_DeGiorgi_HasCampanatoBound_campanatoSeminorm_le
import Theorems.hex_71.hex_4c.Thm_DeGiorgi_holder_hasCampanatoBound

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution
    {u : E → ℝ} {x₀ : E} {R α C_hold : ℝ}
    (hα : 0 < α) (hR : 0 < R) (hC_hold : 0 ≤ C_hold)
    (hhold : ∀ x ∈ Metric.ball x₀ R, ∀ y ∈ Metric.ball x₀ R,
      |u x - u y| ≤ C_hold * ‖x - y‖ ^ α) :
    campanatoSeminorm u x₀ R α ≤ C_hold * (2 : ℝ) ^ α := by
  exact (holder_hasCampanatoBound hα hC_hold hhold).campanatoSeminorm_le hR
end DeGiorgi
