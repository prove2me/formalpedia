-- Prove2me | Definitions.hex_e4.hex_96.Def_ZRS24_07
-- name    : ZRS24_07
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:17:02.125075+00:00
-- url     : https://prove2.me/theorems/e496c11c-4c40-58ba-99f1-6eb3812ee2fc
-- title:
--   RSBounds mobius003 port ZRS24_07
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0314.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_329515008 : largeCheck 329515008 18 28 10365 1047 1263 = true := by decide +kernel

theorem seg_329777152 : largeCheck 329777152 18 28 10369 1263 1272 = true := by decide +kernel

theorem seg_330039296 : largeCheck 330039296 18 28 10373 1272 2353 = true := by decide +kernel
end MoebiusCert.Large


