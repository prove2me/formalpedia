-- Prove2me | Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
-- name    : DeGiorgi_Poincare
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T15:41:18.655301+00:00
-- url     : https://prove2.me/theorems/144fae57-8fbc-598f-b150-311bf7cf1fcc
-- title:
--   Poincare
-- statement:
--   Definitions and structural lemmas for Poincare, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Poincare.lean

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_b7.hex_19.Def_DeGiorgi_WholeSpaceSobolev
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set Function
open scoped ENNReal NNReal Topology
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
noncomputable def C_poinc_val (d : ℕ) : ℝ :=
  2 ^ (d + 1) * d
noncomputable def smoothGradNorm (u : E → ℝ) : E → ℝ :=
  fun x => ‖WithLp.toLp 2 (fun i => (fderiv ℝ u x) (EuclideanSpace.single i 1))‖
end DeGiorgi


