-- Prove2me | Definitions.hex_18.hex_98.Def_RS78A10
-- name    : RS78A10
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T07:25:42.728943+00:00
-- url     : https://prove2.me/theorems/18982f62-ef7b-523b-8b92-def32364be58
-- title:
--   RSBounds mobius003 port RS78A10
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


theorem seg_237568 : smallCheck 237568 12 17 (-31) (-52) = true := by decide +kernel
theorem seg_241664 : smallCheck 241664 12 17 (-52) (-31) = true := by decide +kernel
theorem seg_245760 : smallCheck 245760 12 17 (-31) (-32) = true := by decide +kernel
theorem seg_249856 : smallCheck 249856 12 17 (-32) (-21) = true := by decide +kernel
theorem seg_253952 : smallCheck 253952 12 17 (-21) (-56) = true := by decide +kernel

end MoebiusCert.Small


