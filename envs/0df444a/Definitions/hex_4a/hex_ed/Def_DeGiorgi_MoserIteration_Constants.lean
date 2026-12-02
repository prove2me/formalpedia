-- Prove2me | Definitions.hex_4a.hex_ed.Def_DeGiorgi_MoserIteration_Constants
-- name    : DeGiorgi_MoserIteration_Constants
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T19:36:36.135829+00:00
-- url     : https://prove2.me/theorems/4aed674f-8713-51a5-b34a-bb5744df5896
-- title:
--   Constants
-- statement:
--   Definitions and structural lemmas for Constants, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Constants.lean

import Definitions.hex_57.hex_90.Def_DeGiorgi_BallScaling
import Definitions.hex_2c.hex_e4.Def_DeGiorgi_DeGiorgiIteration
import Definitions.hex_19.hex_f3.Def_DeGiorgi_Localization
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
noncomputable def C_MoserAnchor (d : ℕ) [NeZero d] : ℝ :=
  max 1
    (max ((C_DeGiorgi_subsolution_normalized d) ^ 2)
      (8 * (Mst : ℝ) ^ 2 * (C_gns d 2) ^ 2))
noncomputable def moserDecayRatio (d : ℕ) [NeZero d] : ℝ :=
  ((d : ℝ) - 2) / (d : ℝ)
noncomputable def C_Moser (d : ℕ) [NeZero d] : ℝ :=
  let base := C_MoserAnchor d
  if _hd : 2 < (d : ℝ) then
    max base
      (((32 : ℝ) * base) ^ ((d : ℝ) / 2) *
        4 ^ (∑' n : ℕ, (n : ℝ) * moserDecayRatio d ^ n))
  else
    base
end DeGiorgi


