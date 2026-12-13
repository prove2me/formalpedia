-- Prove2me | Definitions.hex_db.hex_b8.Def_ZRS50_14
-- name    : ZRS50_14
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:35:41.832398+00:00
-- url     : https://prove2.me/theorems/dbb8dd30-2c79-57e4-b564-51ddbbdae80d
-- title:
--   RSBounds mobius003 port ZRS50_14
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0649.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_681050112 : largeCheck 681050112 18 29 14901 (-4988) (-4701) = true := by decide +kernel

theorem seg_681312256 : largeCheck 681312256 18 29 14904 (-4701) (-5101) = true := by decide +kernel

theorem seg_681574400 : largeCheck 681574400 18 29 14907 (-5101) (-4609) = true := by decide +kernel
end MoebiusCert.Large


