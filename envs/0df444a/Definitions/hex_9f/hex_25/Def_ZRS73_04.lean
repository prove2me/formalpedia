-- Prove2me | Definitions.hex_9f.hex_25.Def_ZRS73_04
-- name    : ZRS73_04
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:58:08.277919+00:00
-- url     : https://prove2.me/theorems/9f25b647-ede6-57b3-b0b6-7779ac9124d4
-- title:
--   RSBounds mobius003 port ZRS73_04
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0930.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_975699968 : largeCheck 975699968 18 29 17835 4107 5158 = true := by decide +kernel

theorem seg_975962112 : largeCheck 975962112 18 29 17838 5158 5153 = true := by decide +kernel

theorem seg_976224256 : largeCheck 976224256 18 29 17840 5153 5234 = true := by decide +kernel
end MoebiusCert.Large


