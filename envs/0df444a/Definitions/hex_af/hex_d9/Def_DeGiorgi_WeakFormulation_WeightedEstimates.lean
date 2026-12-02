-- Prove2me | Definitions.hex_af.hex_d9.Def_DeGiorgi_WeakFormulation_WeightedEstimates
-- name    : DeGiorgi_WeakFormulation_WeightedEstimates
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T16:05:12.293992+00:00
-- url     : https://prove2.me/theorems/afd96998-002b-5e46-a5f3-9de338e84c33
-- title:
--   Weighted Estimates
-- statement:
--   Definitions and structural lemmas for Weighted Estimates, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/WeightedEstimates.lean

import Definitions.hex_03.hex_a7.Def_DeGiorgi_WeakFormulation_ExistenceTheory
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
end DeGiorgi


