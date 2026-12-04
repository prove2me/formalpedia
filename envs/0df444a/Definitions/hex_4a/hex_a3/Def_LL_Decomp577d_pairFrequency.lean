-- Prove2me | Definitions.hex_4a.hex_a3.Def_LL_Decomp577d_pairFrequency
-- name    : LL_Decomp577d_pairFrequency
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-04T22:30:39.067439+00:00
-- url     : https://prove2.me/theorems/4aa3576f-9bd8-5188-a794-e9bcac48a3ee
-- title:
--   The frequency $p_1^2+p_2^2$ of a pair
-- statement:
--   For a pair $(p_1,p_2)$ of natural numbers, the integer $p_1^2+p_2^2$.

import Mathlib

namespace LL_Decomp577d

noncomputable section

open Finset Real

def pairFrequency (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) ^ 2 + (p.2 : ℤ) ^ 2

end

end LL_Decomp577d


