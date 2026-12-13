-- Prove2me | Definitions.hex_bd.hex_c6.Def_ZRS69_14
-- name    : ZRS69_14
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:54:11.751146+00:00
-- url     : https://prove2.me/theorems/bdc6a836-e37a-5afa-a5cb-015ff3547714
-- title:
--   RSBounds mobius003 port ZRS69_14
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0884.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_927465472 : largeCheck 927465472 18 29 17389 6160 7194 = true := by decide +kernel

theorem seg_927727616 : largeCheck 927727616 18 29 17391 7194 7279 = true := by decide +kernel

theorem seg_927989760 : largeCheck 927989760 18 29 17394 7279 7169 = true := by decide +kernel
end MoebiusCert.Large


