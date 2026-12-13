-- Prove2me | Definitions.hex_4e.hex_42.Def_ZRS40_09
-- name    : ZRS40_09
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:31:18.551654+00:00
-- url     : https://prove2.me/theorems/4e427507-df85-5d25-87c0-049b9d634db7
-- title:
--   RSBounds mobius003 port ZRS40_09
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0521.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_546832384 : largeCheck 546832384 18 29 13352 5447 5309 = true := by decide +kernel

theorem seg_547094528 : largeCheck 547094528 18 29 13355 5309 4850 = true := by decide +kernel

theorem seg_547356672 : largeCheck 547356672 18 29 13358 4850 4910 = true := by decide +kernel
end MoebiusCert.Large


