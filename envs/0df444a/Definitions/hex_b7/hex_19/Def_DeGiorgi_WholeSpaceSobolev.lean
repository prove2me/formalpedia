-- Prove2me | Definitions.hex_b7.hex_19.Def_DeGiorgi_WholeSpaceSobolev
-- name    : DeGiorgi_WholeSpaceSobolev
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T15:34:16.732293+00:00
-- url     : https://prove2.me/theorems/b719bf51-5547-5a5d-8c93-a5baec8ddbcc
-- title:
--   Whole Space Sobolev
-- statement:
--   Definitions and structural lemmas for Whole Space Sobolev, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WholeSpaceSobolev.lean

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set Function
open scoped ENNReal NNReal Topology
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
noncomputable def C_gns (d : ℕ) [NeZero d] (p : ℝ) : ℝ :=
  (MeasureTheory.SNormLESNormFDerivOfEqConst (F := ℝ)
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) p : ℝ≥0)
end DeGiorgi


