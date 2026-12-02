-- Prove2me | Definitions.hex_6e.hex_1c.Def_DeGiorgi_Crossover_PublicEstimate
-- name    : DeGiorgi_Crossover_PublicEstimate
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:45:01.179591+00:00
-- url     : https://prove2.me/theorems/6e1c2166-7ef1-5692-9af9-494f7d9d4bd3
-- title:
--   Public Estimate
-- statement:
--   Definitions and structural lemmas for Public Estimate, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/PublicEstimate.lean

import Definitions.hex_8b.hex_6d.Def_DeGiorgi_Crossover_ProductBound
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Cmo" =>
  ((volume.real (Metric.ball (0 : E) 1)) ^ (-(1 / 2 : ℝ)) * C_poinc_val d)
end DeGiorgi


