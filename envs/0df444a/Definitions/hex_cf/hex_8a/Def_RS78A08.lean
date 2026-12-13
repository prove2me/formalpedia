-- Prove2me | Definitions.hex_cf.hex_8a.Def_RS78A08
-- name    : RS78A08
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T07:25:40.985262+00:00
-- url     : https://prove2.me/theorems/cf8a4a83-88ab-5570-afe6-8fd1506a2b1f
-- title:
--   RSBounds mobius003 port RS78A08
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


theorem seg_196608 : smallCheck 196608 12 17 1 (-1) = true := by decide +kernel
theorem seg_200704 : smallCheck 200704 12 17 (-1) 69 = true := by decide +kernel
theorem seg_204800 : smallCheck 204800 12 17 69 (-69) = true := by decide +kernel
theorem seg_208896 : smallCheck 208896 12 17 (-69) (-26) = true := by decide +kernel
theorem seg_212992 : smallCheck 212992 12 17 (-26) (-20) = true := by decide +kernel

end MoebiusCert.Small


