-- Prove2me | Definitions.hex_fd.hex_6c.Def_V2T30_TIIDefs
-- name    : V2T30_TIIDefs
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-12T01:44:12.116878+00:00
-- url     : https://prove2.me/theorems/fd6c53a6-f5ec-5d13-8561-a5e34d5d1a56
-- title:
--   V2T30_TIIDefs
-- statement:
--   kappa_1(x,U,V) := 2/pi^2 + zeta3*sqrt(x/V)/U, the Type II main-term constant of [H, (6.37)].

import Mathlib
import Definitions.hex_53.hex_b6.Def_TGRZ_TG17b_Zeta3

open scoped BigOperators Classical

namespace TernaryGoldbach.MinorArcs

open Real

noncomputable def kap1 (x U V : ℝ) : ℝ := 2 / π ^ 2 + zeta3 * √(x / V) / U

end TernaryGoldbach.MinorArcs


