-- Prove2me | Definitions.hex_a8.hex_a7.Def_ZRS27_07
-- name    : ZRS27_07
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:20:28.388218+00:00
-- url     : https://prove2.me/theorems/a8a70707-1d61-5de7-9661-3c6d41b00aae
-- title:
--   RSBounds mobius003 port ZRS27_07
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0355.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_372506624 : largeCheck 372506624 18 28 11020 4657 5099 = true := by decide +kernel

theorem seg_372768768 : largeCheck 372768768 18 28 11024 5099 5825 = true := by decide +kernel

theorem seg_373030912 : largeCheck 373030912 18 28 11028 5825 6124 = true := by decide +kernel
end MoebiusCert.Large


