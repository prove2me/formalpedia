-- Prove2me | Definitions.hex_9e.hex_77.Def_DeGiorgi_Crossover_LocalIntegrability
-- name    : DeGiorgi_Crossover_LocalIntegrability
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:23:28.624686+00:00
-- url     : https://prove2.me/theorems/9e777222-d225-56d4-b1b9-502ed6eac141
-- title:
--   Local Integrability
-- statement:
--   Definitions and structural lemmas for Local Integrability, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/LocalIntegrability.lean

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Definitions.hex_ee.hex_1b.Def_DeGiorgi_Oscillation
import Definitions.hex_22.hex_ce.Def_DeGiorgi_FiniteCover
import Definitions.hex_87.hex_4f.Def_DeGiorgi_SobolevPoincare
import Definitions.hex_86.hex_39.Def_DeGiorgi_SobolevChainRule
import Definitions.hex_30.hex_6c.Def_DeGiorgi_UnitBallApproximation
import Definitions.hex_19.hex_f3.Def_DeGiorgi_Localization
import Definitions.hex_c9.hex_ad.Def_DeGiorgi_Supersolutions
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
noncomputable def c_crossover_bmo_scale (d : ℕ) [NeZero d] : ℝ :=
  ((volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ (-(1 / 2 : ℝ)) * C_poinc_val d) *
    (1 / 2 : ℝ) ^ (1 - (d : ℝ) / 2) *
    (8 * (Mst : ℝ) * (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ ((1 : ℝ) / 2))
noncomputable def crossover_big_bmo_scale (d : ℕ) [NeZero d] : ℝ :=
  12 * (Mst : ℝ) * C_poinc_val d * (4 / 3 : ℝ) ^ ((d : ℝ) / 2)
noncomputable def c_crossover' (d : ℕ) [NeZero d] : ℝ :=
  1 / (2 * C_JN d * c_crossover_bmo_scale d + 1)
local notation "Cmo" =>
  ((volume.real (Metric.ball (0 : E) 1)) ^ (-(1 / 2 : ℝ)) * C_poinc_val d)
end DeGiorgi


