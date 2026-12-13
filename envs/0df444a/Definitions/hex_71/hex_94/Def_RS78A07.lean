-- Prove2me | Definitions.hex_71.hex_94.Def_RS78A07
-- name    : RS78A07
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T07:25:41.984211+00:00
-- url     : https://prove2.me/theorems/719454a6-d2a8-5e11-b2d5-3dca095ad03b
-- title:
--   RSBounds mobius003 port RS78A07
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


theorem seg_176128 : smallCheck 176128 12 17 97 64 = true := by decide +kernel
theorem seg_180224 : smallCheck 180224 12 17 64 21 = true := by decide +kernel
theorem seg_184320 : smallCheck 184320 12 17 21 35 = true := by decide +kernel
theorem seg_188416 : smallCheck 188416 12 17 35 56 = true := by decide +kernel
theorem seg_192512 : smallCheck 192512 12 17 56 1 = true := by decide +kernel

end MoebiusCert.Small


