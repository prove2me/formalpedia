-- Prove2me | Definitions.hex_69.hex_ea.Def_ZRS64_14
-- name    : ZRS64_14
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:48:48.218146+00:00
-- url     : https://prove2.me/theorems/69eaf8fa-f29d-58d0-a509-809fd60631e3
-- title:
--   RSBounds mobius003 port ZRS64_14
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0818.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_858259456 : largeCheck 858259456 18 29 16728 (-2884) (-2536) = true := by decide +kernel

theorem seg_858521600 : largeCheck 858521600 18 29 16730 (-2536) (-3192) = true := by decide +kernel

theorem seg_858783744 : largeCheck 858783744 18 29 16733 (-3192) (-3173) = true := by decide +kernel
end MoebiusCert.Large


