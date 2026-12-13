-- Prove2me | Definitions.hex_84.hex_6d.Def_ZRS58_17
-- name    : ZRS58_17
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:43:53.475376+00:00
-- url     : https://prove2.me/theorems/846dd6ec-6249-5b16-9aa8-248170038443
-- title:
--   RSBounds mobius003 port ZRS58_17
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0746.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_782499840 : largeCheck 782499840 18 29 15972 4918 5288 = true := by decide +kernel

theorem seg_782761984 : largeCheck 782761984 18 29 15975 5288 5541 = true := by decide +kernel

theorem seg_783024128 : largeCheck 783024128 18 29 15978 5541 5452 = true := by decide +kernel
end MoebiusCert.Large


