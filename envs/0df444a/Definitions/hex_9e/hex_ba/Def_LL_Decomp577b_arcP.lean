-- Prove2me | Definitions.hex_9e.hex_ba.Def_LL_Decomp577b_arcP
-- name    : LL_Decomp577b_arcP
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-04T22:36:48.178128+00:00
-- url     : https://prove2.me/theorems/9eba5056-86e9-5ce7-9dfa-8a0b001b1277
-- title:
--   The arc parameter $P=n^{1/6-10^{-20}}$
-- statement:
--   For a natural number $n$, $P(n)=n^{1/6-10^{-20}}$ as a real power.

import Mathlib

namespace LL_Decomp577b

noncomputable section

open Finset Real

noncomputable def arcP (n : ℕ) : ℝ := (n : ℝ) ^ (1 / 6 - 1 / 10 ^ 20 : ℝ)

end

end LL_Decomp577b


