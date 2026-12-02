-- Prove2me | Definitions.hex_41.hex_07.Def_DeGiorgi_MoserIteration_CutoffPrep_WitnessConstruction
-- name    : DeGiorgi_MoserIteration_CutoffPrep_WitnessConstruction
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T23:49:24.792789+00:00
-- url     : https://prove2.me/theorems/41077cac-9f96-5c75-a7e7-e88e6adb97ac
-- title:
--   Witness Construction
-- statement:
--   Definitions and structural lemmas for Witness Construction, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/WitnessConstruction.lean

import Definitions.hex_4c.hex_72.Def_DeGiorgi_MoserIteration_CutoffPrep_RegularizedEnergy
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
end DeGiorgi


