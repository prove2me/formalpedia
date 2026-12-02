-- Prove2me | Definitions.hex_52.hex_de.Def_DeGiorgi_MoserIteration_CutoffPrep_PreEstimate
-- name    : DeGiorgi_MoserIteration_CutoffPrep_PreEstimate
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T23:50:58.88472+00:00
-- url     : https://prove2.me/theorems/52de3057-474a-5b10-ad5b-cc774313d7e2
-- title:
--   Pre Estimate
-- statement:
--   Definitions and structural lemmas for Pre Estimate, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/PreEstimate.lean

import Definitions.hex_41.hex_07.Def_DeGiorgi_MoserIteration_CutoffPrep_WitnessConstruction
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
end DeGiorgi


