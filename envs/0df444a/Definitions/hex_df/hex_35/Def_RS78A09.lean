-- Prove2me | Definitions.hex_df.hex_35.Def_RS78A09
-- name    : RS78A09
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T07:25:42.8668+00:00
-- url     : https://prove2.me/theorems/df35d126-fe09-5a66-8e7d-092b1f6e35c8
-- title:
--   RSBounds mobius003 port RS78A09
-- statement:
--   Mechanical port of 0 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming. segment table port (large/small Moebius chains).
-- source:
--   Garald1/RSBounds @  ::

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
import Definitions.hex_89.hex_ea.Def_ZRS74_N
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace MoebiusCert.Small


theorem seg_217088 : smallCheck 217088 12 17 (-20) (-41) = true := by decide +kernel
theorem seg_221184 : smallCheck 221184 12 17 (-41) (-67) = true := by decide +kernel
theorem seg_225280 : smallCheck 225280 12 17 (-67) (-95) = true := by decide +kernel
theorem seg_229376 : smallCheck 229376 12 17 (-95) (-70) = true := by decide +kernel
theorem seg_233472 : smallCheck 233472 12 17 (-70) (-31) = true := by decide +kernel

end MoebiusCert.Small


