-- Prove2me | Definitions.hex_d4.hex_85.Def_RS78A01
-- name    : RS78A01
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T07:25:14.061374+00:00
-- url     : https://prove2.me/theorems/d4850295-2093-56b1-bf27-8e1157d96155
-- title:
--   RSBounds mobius003 port RS78A01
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


theorem seg_53248 : smallCheck 53248 12 15 12 (-62) = true := by decide +kernel
theorem seg_57344 : smallCheck 57344 12 15 (-62) (-54) = true := by decide +kernel
theorem seg_61440 : smallCheck 61440 12 15 (-54) 14 = true := by decide +kernel
theorem seg_65536 : smallCheck 65536 12 16 14 92 = true := by decide +kernel
theorem seg_69632 : smallCheck 69632 12 16 92 36 = true := by decide +kernel

end MoebiusCert.Small


