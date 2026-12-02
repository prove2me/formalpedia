-- Prove2me | Definitions.hex_ee.hex_c1.Def_DeGiorgi_DeGiorgiIteration_Linfty
-- name    : DeGiorgi_DeGiorgiIteration_Linfty
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T19:33:55.918947+00:00
-- url     : https://prove2.me/theorems/eec18590-a04b-5a22-ad55-ded896c18465
-- title:
--   Linfty
-- statement:
--   Definitions and structural lemmas for Linfty, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Linfty.lean

import Definitions.hex_99.hex_de.Def_DeGiorgi_DeGiorgiIteration_Recurrence
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
namespace DeGiorgi
section LinftyAssembly
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
noncomputable def deGiorgiEnergySeq
    (u : E → ℝ) (x₀ : E) (lamStar : ℝ) (n : ℕ) : ℝ :=
  ∫ x in Metric.ball x₀ (deGiorgiRadius n), |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2 ∂volume
noncomputable def C_DeGiorgiSmallness (d : ℕ) (K : ℝ) : ℝ :=
  (K * (2 : ℝ) ^ (6 + 8 / (d : ℝ))) ^ ((d : ℝ) / 4) *
    (deGiorgiRecurrenceBase d) ^ (((d : ℝ) ^ 2) / 8)
noncomputable def K_DeGiorgi_subsolution
    (d : ℕ) [NeZero d]
    (A : EllipticCoeff d (Metric.ball (0 : AmbientSpace d) 1)) : ℝ :=
  (C_gns d 2) ^ 2 * (8 * (ellipticityRatio A + 1) * (2 * (Mst : ℝ)) ^ 2) + 1
noncomputable def C_DeGiorgi_subsolution
    (d : ℕ) [NeZero d]
    (A : EllipticCoeff d (Metric.ball (0 : AmbientSpace d) 1)) : ℝ :=
  C_DeGiorgiSmallness d (K_DeGiorgi_subsolution d A)
noncomputable def C_DeGiorgi (d : ℕ) [NeZero d] : ℝ :=
  (C_gns d 2) ^ 2
noncomputable def K_DeGiorgi_subsolution_normalized
    (d : ℕ) [NeZero d] : ℝ :=
  2 * (C_gns d 2) ^ 2 * (8 * (2 * (Mst : ℝ)) ^ 2) + 1
noncomputable def C_DeGiorgi_subsolution_normalized
    (d : ℕ) [NeZero d] : ℝ :=
  C_DeGiorgiSmallness d (K_DeGiorgi_subsolution_normalized d)
end LinftyAssembly
end DeGiorgi


