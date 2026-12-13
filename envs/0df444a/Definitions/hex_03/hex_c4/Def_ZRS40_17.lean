-- Prove2me | Definitions.hex_03.hex_c4.Def_ZRS40_17
-- name    : ZRS40_17
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:31:48.03992+00:00
-- url     : https://prove2.me/theorems/03c4b67c-426e-5fe1-ae2c-14b968028f6b
-- title:
--   RSBounds mobius003 port ZRS40_17
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0526.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_551813120 : largeCheck 551813120 18 29 13413 4781 4733 = true := by decide +kernel

theorem seg_552075264 : largeCheck 552075264 18 29 13416 4733 4682 = true := by decide +kernel

theorem seg_552337408 : largeCheck 552337408 18 29 13419 4682 4420 = true := by decide +kernel
end MoebiusCert.Large


