-- Prove2me | Definitions.hex_f1.hex_c3.Def_ZRS25_14
-- name    : ZRS25_14
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:19:03.917013+00:00
-- url     : https://prove2.me/theorems/f1c3c0f3-86e0-589f-aff0-bd0274678de2
-- title:
--   RSBounds mobius003 port ZRS25_14
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0332.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_348651520 : largeCheck 348651520 18 28 10661 4116 3854 = true := by decide +kernel

theorem seg_348913664 : largeCheck 348913664 18 28 10665 3854 3453 = true := by decide +kernel

theorem seg_349175808 : largeCheck 349175808 18 28 10669 3453 3552 = true := by decide +kernel
end MoebiusCert.Large


