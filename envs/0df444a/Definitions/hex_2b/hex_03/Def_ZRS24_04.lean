-- Prove2me | Definitions.hex_2b.hex_03.Def_ZRS24_04
-- name    : ZRS24_04
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:16:38.178477+00:00
-- url     : https://prove2.me/theorems/2b038e6e-626e-5792-b5ba-a0a4b3e33a36
-- title:
--   RSBounds mobius003 port ZRS24_04
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0312.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_327680000 : largeCheck 327680000 18 28 10336 588 666 = true := by decide +kernel

theorem seg_327942144 : largeCheck 327942144 18 28 10340 666 375 = true := by decide +kernel

theorem seg_328204288 : largeCheck 328204288 18 28 10344 375 941 = true := by decide +kernel
end MoebiusCert.Large


