-- Prove2me | Definitions.hex_6b.hex_09.Def_ZRS25_02
-- name    : ZRS25_02
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:18:07.713748+00:00
-- url     : https://prove2.me/theorems/6b093ecf-8421-5445-bcd8-984f0d07c0b0
-- title:
--   RSBounds mobius003 port ZRS25_02
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0325.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_341049344 : largeCheck 341049344 18 28 10544 2046 2314 = true := by decide +kernel

theorem seg_341311488 : largeCheck 341311488 18 28 10549 2314 1678 = true := by decide +kernel

theorem seg_341573632 : largeCheck 341573632 18 28 10553 1678 1686 = true := by decide +kernel
end MoebiusCert.Large


