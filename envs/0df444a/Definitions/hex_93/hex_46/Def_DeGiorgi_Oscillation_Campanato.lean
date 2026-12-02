-- Prove2me | Definitions.hex_93.hex_46.Def_DeGiorgi_Oscillation_Campanato
-- name    : DeGiorgi_Oscillation_Campanato
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:10:54.852476+00:00
-- url     : https://prove2.me/theorems/93465a33-6905-5731-92b8-a6aea131fb09
-- title:
--   Campanato
-- statement:
--   Definitions and structural lemmas for Campanato, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/Campanato.lean

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
namespace DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
def CampanatoBall (x₀ : E) (R : ℝ) :=
  {p : E × ℝ // 0 < p.2 ∧ p.2 ≤ R ∧ Metric.ball p.1 p.2 ⊆ Metric.ball x₀ R}
namespace CampanatoBall
def center {x₀ : E} {R : ℝ} (b : CampanatoBall x₀ R) : E := b.1.1
def radius {x₀ : E} {R : ℝ} (b : CampanatoBall x₀ R) : ℝ := b.1.2
end CampanatoBall
noncomputable def campanatoBallValue
    (u : E → ℝ) (α : ℝ) {x₀ : E} {R : ℝ} (b : CampanatoBall x₀ R) : ℝ :=
  (CampanatoBall.radius b)⁻¹ ^ α *
    ⨍ x in Metric.ball (CampanatoBall.center b) (CampanatoBall.radius b),
      |u x - ⨍ z in Metric.ball (CampanatoBall.center b) (CampanatoBall.radius b), u z| ∂volume
noncomputable def campanatoSeminorm (u : E → ℝ) (x₀ : E) (R : ℝ) (α : ℝ) : ℝ :=
  sSup (Set.range (campanatoBallValue u α (x₀ := x₀) (R := R)))
def HasCampanatoBound (u : E → ℝ) (x₀ : E) (R α C : ℝ) : Prop :=
  ∀ b : CampanatoBall x₀ R,
    IntegrableOn u (Metric.ball (CampanatoBall.center b) (CampanatoBall.radius b)) volume ∧
      campanatoBallValue u α b ≤ C
noncomputable def dyadicBallAverage (u : E → ℝ) (x : E) (ρ : ℝ) (n : ℕ) : ℝ :=
  ⨍ z in Metric.ball x (ρ / (2 : ℝ) ^ n), u z ∂volume
noncomputable def C_campanato_holder (d : ℕ) (α : ℝ) : ℝ :=
  (2 : ℝ) ^ (d + 3) / (1 - (2 : ℝ) ^ (-α))
noncomputable def dyadicBallAverageLimit
    (u : E → ℝ) (x : E) (ρ : ℝ) : ℝ :=
  limUnder atTop (dyadicBallAverage u x ρ)
end DeGiorgi


