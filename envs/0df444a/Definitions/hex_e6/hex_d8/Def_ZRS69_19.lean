-- Prove2me | Definitions.hex_e6.hex_d8.Def_ZRS69_19
-- name    : ZRS69_19
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:54:42.340995+00:00
-- url     : https://prove2.me/theorems/e6d8305b-beeb-5dc6-8066-4aaa4a39cd59
-- title:
--   RSBounds mobius003 port ZRS69_19
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0887.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_930611200 : largeCheck 930611200 18 29 17418 8369 8024 = true := by decide +kernel

theorem seg_930873344 : largeCheck 930873344 18 29 17421 8024 8077 = true := by decide +kernel

theorem seg_931135488 : largeCheck 931135488 18 29 17423 8077 7975 = true := by decide +kernel
end MoebiusCert.Large


