-- Prove2me | Definitions.hex_d1.hex_a8.Def_RS78A06
-- name    : RS78A06
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T07:25:14.61101+00:00
-- url     : https://prove2.me/theorems/d1a899f5-7c74-5741-bdbf-c5f150f6396a
-- title:
--   RSBounds mobius003 port RS78A06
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


theorem seg_155648 : smallCheck 155648 12 17 (-63) (-67) = true := by decide +kernel
theorem seg_159744 : smallCheck 159744 12 17 (-67) 5 = true := by decide +kernel
theorem seg_163840 : smallCheck 163840 12 17 5 51 = true := by decide +kernel
theorem seg_167936 : smallCheck 167936 12 17 51 81 = true := by decide +kernel
theorem seg_172032 : smallCheck 172032 12 17 81 97 = true := by decide +kernel

end MoebiusCert.Small


