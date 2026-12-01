-- Prove2me | solution 1 for HodgeChi.quintica_chi_menos_200
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:09:53.918813+00:00
-- url     : https://prove2.me/submissions/9e12cc81-ae4f-4ff5-b361-1695986c5f85

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib

set_option autoImplicit true
open HodgeChi
namespace HodgeChi
theorem _root_.solution :
    (10 * 5 - 10 * 5 ^ 2 + 5 * 5 ^ 3 - 5 ^ 4 : ℤ) = -200 := by norm_num
end HodgeChi
