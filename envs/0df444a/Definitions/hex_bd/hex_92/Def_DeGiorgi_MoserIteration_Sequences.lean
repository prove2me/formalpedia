-- Prove2me | Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
-- name    : DeGiorgi_MoserIteration_Sequences
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T19:39:04.081194+00:00
-- url     : https://prove2.me/theorems/bd926a54-c590-546f-9ff6-2eaba5eb35d5
-- title:
--   Sequences
-- statement:
--   Definitions and structural lemmas for Sequences, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Sequences.lean

import Definitions.hex_4a.hex_ed.Def_DeGiorgi_MoserIteration_Constants
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
noncomputable def moserChi (d : ℕ) [NeZero d] : ℝ :=
  (d : ℝ) / ((d : ℝ) - 2)
noncomputable def moserRadius (n : ℕ) : ℝ :=
  (1 + (1 / 2 : ℝ) ^ n) / 2
noncomputable def moserExponentSeq (d : ℕ) [NeZero d] (p₀ : ℝ) (n : ℕ) : ℝ :=
  p₀ * moserChi d ^ n
end DeGiorgi


