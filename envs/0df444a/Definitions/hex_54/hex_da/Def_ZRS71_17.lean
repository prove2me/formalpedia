-- Prove2me | Definitions.hex_54.hex_da.Def_ZRS71_17
-- name    : ZRS71_17
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:57:36.928803+00:00
-- url     : https://prove2.me/theorems/54dac0b1-bad4-5d7b-bbc4-056bee18fecc
-- title:
--   RSBounds mobius003 port ZRS71_17
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0912.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_956563456 : largeCheck 956563456 18 29 17660 6091 5551 = true := by decide +kernel

theorem seg_956825600 : largeCheck 956825600 18 29 17662 5551 5155 = true := by decide +kernel

theorem seg_957087744 : largeCheck 957087744 18 29 17664 5155 4913 = true := by decide +kernel
end MoebiusCert.Large


