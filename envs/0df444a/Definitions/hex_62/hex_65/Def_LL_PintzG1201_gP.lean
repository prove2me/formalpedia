-- Prove2me | Definitions.hex_62.hex_65.Def_LL_PintzG1201_gP
-- name    : LL_PintzG1201_gP
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-01T08:56:10.948366+00:00
-- url     : https://prove2.me/theorems/62652964-092f-5599-be0e-253ad56d92ab
-- title:
--   The polynomial weight $g(u) = (2-u)^3(4+6u+u^2)/30$
-- statement:
--   For real $u$, $g(u) = (2-u)^3(4+6u+u^2)/30$; this is display (4.18) on page 14 of Pintz, arXiv:1804.09084v2.

import Mathlib

namespace LL_PintzG1201

noncomputable section

open Finset

noncomputable def gP (u : ℝ) : ℝ := (2 - u) ^ 3 * (4 + 6 * u + u ^ 2) / 30

end

end LL_PintzG1201


