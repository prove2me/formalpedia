-- Prove2me | Definitions.hex_65.hex_4a.Def_ZRS40_12
-- name    : ZRS40_12
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:31:21.113064+00:00
-- url     : https://prove2.me/theorems/654a1f7e-fb18-52fa-b01e-c76ea486dd56
-- title:
--   RSBounds mobius003 port ZRS40_12
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0523.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_548667392 : largeCheck 548667392 18 29 13374 5131 5334 = true := by decide +kernel

theorem seg_548929536 : largeCheck 548929536 18 29 13378 5334 5960 = true := by decide +kernel

theorem seg_549191680 : largeCheck 549191680 18 29 13381 5960 6178 = true := by decide +kernel
end MoebiusCert.Large


