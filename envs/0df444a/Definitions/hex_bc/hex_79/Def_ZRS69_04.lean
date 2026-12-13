-- Prove2me | Definitions.hex_bc.hex_79.Def_ZRS69_04
-- name    : ZRS69_04
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:53:40.267734+00:00
-- url     : https://prove2.me/theorems/bc795f87-8cd6-5da9-9ee1-9a09d4772177
-- title:
--   RSBounds mobius003 port ZRS69_04
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0878.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_921174016 : largeCheck 921174016 18 29 17330 3599 3918 = true := by decide +kernel

theorem seg_921436160 : largeCheck 921436160 18 29 17332 3918 3983 = true := by decide +kernel

theorem seg_921698304 : largeCheck 921698304 18 29 17335 3983 4024 = true := by decide +kernel
end MoebiusCert.Large


