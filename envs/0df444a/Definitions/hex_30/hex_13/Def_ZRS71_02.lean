-- Prove2me | Definitions.hex_30.hex_13.Def_ZRS71_02
-- name    : ZRS71_02
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:55:08.723217+00:00
-- url     : https://prove2.me/theorems/301351ff-dcc3-51a6-b60a-381875f1f515
-- title:
--   RSBounds mobius003 port ZRS71_02
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0903.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_947126272 : largeCheck 947126272 18 29 17572 8045 7964 = true := by decide +kernel

theorem seg_947388416 : largeCheck 947388416 18 29 17575 7964 7275 = true := by decide +kernel

theorem seg_947650560 : largeCheck 947650560 18 29 17577 7275 6818 = true := by decide +kernel
end MoebiusCert.Large


