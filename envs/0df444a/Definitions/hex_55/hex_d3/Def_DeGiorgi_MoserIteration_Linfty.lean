-- Prove2me | Definitions.hex_55.hex_d3.Def_DeGiorgi_MoserIteration_Linfty
-- name    : DeGiorgi_MoserIteration_Linfty
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T23:54:00.268475+00:00
-- url     : https://prove2.me/theorems/55d3bf6b-6e96-55a7-a0ce-f6a2d960614a
-- title:
--   Linfty
-- statement:
--   Definitions and structural lemmas for Linfty, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Linfty.lean

import Definitions.hex_ff.hex_8c.Def_DeGiorgi_MoserIteration_Iteration
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
end DeGiorgi


