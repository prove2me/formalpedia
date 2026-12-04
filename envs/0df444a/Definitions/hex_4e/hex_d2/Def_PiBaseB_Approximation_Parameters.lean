-- Prove2me | Definitions.hex_4e.hex_d2.Def_PiBaseB_Approximation_Parameters
-- name    : PiBaseB_Approximation_Parameters
-- status  : Definition
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T10:12:12.587489+00:00
-- url     : https://prove2.me/theorems/4ed23aac-1dae-5070-8cd5-72030b05053e
-- title:
--   Positivity of the polynomial height scale
-- statement:
--   The height parameter A exceeds the positive jet parameter. Its positivity allows the asymptotic estimates to use positive real heights.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/OAI/NumberTheory/PiExponent/Approximation/Parameters.lean

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation

namespace OAI

namespace PiExponent

namespace Parameters

variable {ν : ℝ} (p : Parameters ν)

theorem A_pos : 0 < (p.A : ℝ) := lt_trans p.theta_pos p.theta_lt_A

end Parameters

end PiExponent

end OAI


