-- Prove2me | Definitions.hex_20.hex_b0.Def_RS78A03
-- name    : RS78A03
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T07:25:15.844334+00:00
-- url     : https://prove2.me/theorems/20b0f780-a3db-5cc3-93d9-432f2d554f2c
-- title:
--   RSBounds mobius003 port RS78A03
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


theorem seg_94208 : smallCheck 94208 12 16 (-71) (-76) = true := by decide +kernel
theorem seg_98304 : smallCheck 98304 12 16 (-76) (-59) = true := by decide +kernel
theorem seg_102400 : smallCheck 102400 12 16 (-59) (-30) = true := by decide +kernel
theorem seg_106496 : smallCheck 106496 12 16 (-30) 4 = true := by decide +kernel
theorem seg_110592 : smallCheck 110592 12 16 4 91 = true := by decide +kernel

end MoebiusCert.Small


