-- Prove2me | Definitions.hex_2f.hex_45.Def_DeGiorgi_ScaledBallEstimates
-- name    : DeGiorgi_ScaledBallEstimates
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:47:08.078388+00:00
-- url     : https://prove2.me/theorems/2f458751-0925-5faf-b696-1c0be9ca12d2
-- title:
--   Scaled Ball Estimates
-- statement:
--   Definitions and structural lemmas for Scaled Ball Estimates, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/ScaledBallEstimates.lean

import Definitions.hex_57.hex_90.Def_DeGiorgi_BallScaling
import Definitions.hex_19.hex_f3.Def_DeGiorgi_Localization
import Definitions.hex_38.hex_9b.Def_DeGiorgi_WeakHarnack
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
noncomputable def C_weakHarnack_of (d : ℕ) [NeZero d] : ℝ :=
  if hd : 2 < (d : ℝ) then C_weakHarnack d hd else 1
end DeGiorgi


