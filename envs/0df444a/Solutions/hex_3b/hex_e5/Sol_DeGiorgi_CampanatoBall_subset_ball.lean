-- Prove2me | solution 1 for DeGiorgi.CampanatoBall.subset_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:33:26.157926+00:00
-- url     : https://prove2.me/submissions/792401a1-d978-40c8-8d57-04c4a208e028

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_93.hex_46.Def_DeGiorgi_Oscillation_Campanato

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
open DeGiorgi.CampanatoBall
namespace DeGiorgi.CampanatoBall
theorem _root_.solution {x₀ : E} {R : ℝ} (b : CampanatoBall x₀ R) :
    Metric.ball b.center b.radius ⊆ Metric.ball x₀ R := b.2.2.2
end DeGiorgi.CampanatoBall
