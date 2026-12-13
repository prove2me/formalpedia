-- Prove2me | Definitions.hex_47.hex_dd.Def_ZRS16_14
-- name    : ZRS16_14
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:16:03.408704+00:00
-- url     : https://prove2.me/theorems/47dd811f-8c29-5086-a45f-ca8a553a1395
-- title:
--   RSBounds mobius003 port ZRS16_14
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0212.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_222822400 : largeCheck 222822400 18 27 8523 4004 3428 = true := by decide +kernel

theorem seg_223084544 : largeCheck 223084544 18 27 8528 3428 3109 = true := by decide +kernel

theorem seg_223346688 : largeCheck 223346688 18 27 8533 3109 2937 = true := by decide +kernel
end MoebiusCert.Large


