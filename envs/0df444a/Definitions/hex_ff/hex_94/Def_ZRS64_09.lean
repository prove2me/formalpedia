-- Prove2me | Definitions.hex_ff.hex_94.Def_ZRS64_09
-- name    : ZRS64_09
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:48:43.748811+00:00
-- url     : https://prove2.me/theorems/ff94b6bb-849f-55b7-9595-898e505f15ad
-- title:
--   RSBounds mobius003 port ZRS64_09
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0815.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_855113728 : largeCheck 855113728 18 29 16697 (-2084) (-2628) = true := by decide +kernel

theorem seg_855375872 : largeCheck 855375872 18 29 16699 (-2628) (-2812) = true := by decide +kernel

theorem seg_855638016 : largeCheck 855638016 18 29 16702 (-2812) (-2668) = true := by decide +kernel
end MoebiusCert.Large


