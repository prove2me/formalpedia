-- Prove2me | Definitions.hex_6f.hex_ba.Def_ZRS56_02
-- name    : ZRS56_02
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:41:52.070422+00:00
-- url     : https://prove2.me/theorems/6fba7f77-8d12-5a83-b008-7c63e361ee73
-- title:
--   RSBounds mobius003 port ZRS56_02
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0714.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_748945408 : largeCheck 748945408 18 29 15626 1227 1544 = true := by decide +kernel

theorem seg_749207552 : largeCheck 749207552 18 29 15629 1544 1810 = true := by decide +kernel

theorem seg_749469696 : largeCheck 749469696 18 29 15631 1810 1498 = true := by decide +kernel
end MoebiusCert.Large


