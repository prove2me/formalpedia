-- Prove2me | Definitions.hex_84.hex_b7.Def_ZRS60_12
-- name    : ZRS60_12
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:44:52.646934+00:00
-- url     : https://prove2.me/theorems/84b710df-6164-5d20-9ef3-474ca2e010e0
-- title:
--   RSBounds mobius003 port ZRS60_12
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0767.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_804519936 : largeCheck 804519936 18 29 16195 1199 908 = true := by decide +kernel

theorem seg_804782080 : largeCheck 804782080 18 29 16198 908 165 = true := by decide +kernel

theorem seg_805044224 : largeCheck 805044224 18 29 16201 165 408 = true := by decide +kernel
end MoebiusCert.Large


