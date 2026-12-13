-- Prove2me | Definitions.hex_40.hex_b6.Def_RS78A04
-- name    : RS78A04
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T07:25:51.896779+00:00
-- url     : https://prove2.me/theorems/40b614d6-400a-5020-bb42-807c6db9286b
-- title:
--   RSBounds mobius003 port RS78A04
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


theorem seg_114688 : smallCheck 114688 12 16 91 106 = true := by decide +kernel
theorem seg_118784 : smallCheck 118784 12 16 106 39 = true := by decide +kernel
theorem seg_122880 : smallCheck 122880 12 16 39 28 = true := by decide +kernel
theorem seg_126976 : smallCheck 126976 12 16 28 (-20) = true := by decide +kernel
theorem seg_131072 : smallCheck 131072 12 17 (-20) 5 = true := by decide +kernel

end MoebiusCert.Small


