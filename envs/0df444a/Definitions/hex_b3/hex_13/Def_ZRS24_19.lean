-- Prove2me | Definitions.hex_b3.hex_13.Def_ZRS24_19
-- name    : ZRS24_19
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:17:36.695329+00:00
-- url     : https://prove2.me/theorems/b3130730-88fa-5cc1-b13c-dc4b3cd6011b
-- title:
--   RSBounds mobius003 port ZRS24_19
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0321.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_337117184 : largeCheck 337117184 18 28 10483 2727 3347 = true := by decide +kernel

theorem seg_337379328 : largeCheck 337379328 18 28 10488 3347 2804 = true := by decide +kernel

theorem seg_337641472 : largeCheck 337641472 18 28 10492 2804 3122 = true := by decide +kernel
end MoebiusCert.Large


