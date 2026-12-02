-- Prove2me | Definitions.hex_4c.hex_72.Def_DeGiorgi_MoserIteration_CutoffPrep_RegularizedEnergy
-- name    : DeGiorgi_MoserIteration_CutoffPrep_RegularizedEnergy
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T23:46:39.554256+00:00
-- url     : https://prove2.me/theorems/4c729a3e-0e57-5c6e-bef2-5dfa6d30dcd3
-- title:
--   Regularized Energy
-- statement:
--   Definitions and structural lemmas for Regularized Energy, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/RegularizedEnergy.lean

import Definitions.hex_ac.hex_45.Def_DeGiorgi_MoserIteration_CutoffPrep_RegularizedWitnesses
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
end DeGiorgi


