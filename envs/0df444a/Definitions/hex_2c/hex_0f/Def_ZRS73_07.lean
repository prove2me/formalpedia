-- Prove2me | Definitions.hex_2c.hex_0f.Def_ZRS73_07
-- name    : ZRS73_07
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:58:32.306055+00:00
-- url     : https://prove2.me/theorems/2c0f756d-b2a2-5c0f-84c3-547f233c936d
-- title:
--   RSBounds mobius003 port ZRS73_07
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0932.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_977534976 : largeCheck 977534976 18 29 17852 3655 4778 = true := by decide +kernel

theorem seg_977797120 : largeCheck 977797120 18 29 17855 4778 4468 = true := by decide +kernel

theorem seg_978059264 : largeCheck 978059264 18 29 17857 4468 4572 = true := by decide +kernel
end MoebiusCert.Large


