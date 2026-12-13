-- Prove2me | Definitions.hex_bf.hex_a6.Def_RS78A02
-- name    : RS78A02
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T07:25:19.260317+00:00
-- url     : https://prove2.me/theorems/bfa69ff6-1203-5a8c-81dc-145bacf55ff5
-- title:
--   RSBounds mobius003 port RS78A02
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


theorem seg_73728 : smallCheck 73728 12 16 36 (-10) = true := by decide +kernel
theorem seg_77824 : smallCheck 77824 12 16 (-10) (-21) = true := by decide +kernel
theorem seg_81920 : smallCheck 81920 12 16 (-21) 61 = true := by decide +kernel
theorem seg_86016 : smallCheck 86016 12 16 61 (-9) = true := by decide +kernel
theorem seg_90112 : smallCheck 90112 12 16 (-9) (-71) = true := by decide +kernel

end MoebiusCert.Small


