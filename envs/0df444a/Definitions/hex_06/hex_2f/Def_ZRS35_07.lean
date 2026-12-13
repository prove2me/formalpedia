-- Prove2me | Definitions.hex_06.hex_2f.Def_ZRS35_07
-- name    : ZRS35_07
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:26:02.355853+00:00
-- url     : https://prove2.me/theorems/062f7b6f-0a81-51e2-ad66-8e2bc42ec137
-- title:
--   RSBounds mobius003 port ZRS35_07
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0459.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_481558528 : largeCheck 481558528 18 28 12530 (-2143) (-2130) = true := by decide +kernel

theorem seg_481820672 : largeCheck 481820672 18 28 12533 (-2130) (-2181) = true := by decide +kernel

theorem seg_482082816 : largeCheck 482082816 18 28 12537 (-2181) (-1829) = true := by decide +kernel
end MoebiusCert.Large


