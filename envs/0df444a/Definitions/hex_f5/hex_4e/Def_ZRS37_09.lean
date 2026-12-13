-- Prove2me | Definitions.hex_f5.hex_4e.Def_ZRS37_09
-- name    : ZRS37_09
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:27:31.214045+00:00
-- url     : https://prove2.me/theorems/f54e78d2-cfed-589b-b72a-0587e2fee21b
-- title:
--   RSBounds mobius003 port ZRS37_09
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0483.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_506986496 : largeCheck 506986496 18 28 12856 1727 1934 = true := by decide +kernel

theorem seg_507248640 : largeCheck 507248640 18 28 12860 1934 2064 = true := by decide +kernel

theorem seg_507510784 : largeCheck 507510784 18 28 12863 2064 2230 = true := by decide +kernel
end MoebiusCert.Large


