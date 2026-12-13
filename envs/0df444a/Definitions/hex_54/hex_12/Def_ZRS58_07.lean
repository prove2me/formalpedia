-- Prove2me | Definitions.hex_54.hex_12.Def_ZRS58_07
-- name    : ZRS58_07
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:43:20.917517+00:00
-- url     : https://prove2.me/theorems/5412d7f0-f5fd-5d93-a06b-db5a3f2b57aa
-- title:
--   RSBounds mobius003 port ZRS58_07
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0740.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_776208384 : largeCheck 776208384 18 29 15908 7268 7353 = true := by decide +kernel

theorem seg_776470528 : largeCheck 776470528 18 29 15911 7353 7502 = true := by decide +kernel

theorem seg_776732672 : largeCheck 776732672 18 29 15913 7502 6906 = true := by decide +kernel
end MoebiusCert.Large


