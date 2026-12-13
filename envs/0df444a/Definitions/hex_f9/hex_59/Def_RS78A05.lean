-- Prove2me | Definitions.hex_f9.hex_59.Def_RS78A05
-- name    : RS78A05
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T07:25:15.026226+00:00
-- url     : https://prove2.me/theorems/f9593c61-b8b5-5b95-bffd-02c41dea8a15
-- title:
--   RSBounds mobius003 port RS78A05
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


theorem seg_135168 : smallCheck 135168 12 17 5 (-95) = true := by decide +kernel
theorem seg_139264 : smallCheck 139264 12 17 (-95) (-59) = true := by decide +kernel
theorem seg_143360 : smallCheck 143360 12 17 (-59) (-57) = true := by decide +kernel
theorem seg_147456 : smallCheck 147456 12 17 (-57) (-37) = true := by decide +kernel
theorem seg_151552 : smallCheck 151552 12 17 (-37) (-63) = true := by decide +kernel

end MoebiusCert.Small


