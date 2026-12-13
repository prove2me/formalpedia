-- Prove2me | Definitions.hex_1c.hex_b6.Def_RS78A11
-- name    : RS78A11
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T07:25:38.729044+00:00
-- url     : https://prove2.me/theorems/1cb6164e-63e5-5cd5-b05e-95e3eebba310
-- title:
--   RSBounds mobius003 port RS78A11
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


theorem seg_258048 : smallCheck 258048 12 17 (-56) 24 = true := by decide +kernel

end MoebiusCert.Small


