-- Prove2me | Definitions.hex_7c.hex_78.Def_ZRS48_14
-- name    : ZRS48_14
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:32:50.12972+00:00
-- url     : https://prove2.me/theorems/7c788318-5017-5ae6-b4cb-5c84176b039f
-- title:
--   RSBounds mobius003 port ZRS48_14
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0624.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_654835712 : largeCheck 654835712 18 29 14611 (-2638) (-2483) = true := by decide +kernel

theorem seg_655097856 : largeCheck 655097856 18 29 14614 (-2483) (-3002) = true := by decide +kernel

theorem seg_655360000 : largeCheck 655360000 18 29 14617 (-3002) (-2714) = true := by decide +kernel
end MoebiusCert.Large


