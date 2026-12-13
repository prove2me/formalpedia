-- Prove2me | Definitions.hex_f7.hex_f0.Def_ZRS37_07
-- name    : ZRS37_07
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:27:29.297207+00:00
-- url     : https://prove2.me/theorems/f7f0e4b4-3624-5419-b081-61dbf6be3ed9
-- title:
--   RSBounds mobius003 port ZRS37_07
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0482.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_505675776 : largeCheck 505675776 18 28 12840 1221 1113 = true := by decide +kernel

theorem seg_505937920 : largeCheck 505937920 18 28 12843 1113 1268 = true := by decide +kernel

theorem seg_506200064 : largeCheck 506200064 18 28 12846 1268 1307 = true := by decide +kernel
end MoebiusCert.Large


