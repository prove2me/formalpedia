-- Prove2me | Definitions.hex_53.hex_70.Def_ZRS37_14
-- name    : ZRS37_14
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:27:57.550751+00:00
-- url     : https://prove2.me/theorems/5370af7d-ce6a-5a96-8dc1-ac277a0d8438
-- title:
--   RSBounds mobius003 port ZRS37_14
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0486.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_510132224 : largeCheck 510132224 18 28 12896 3634 3960 = true := by decide +kernel

theorem seg_510394368 : largeCheck 510394368 18 28 12899 3960 4128 = true := by decide +kernel

theorem seg_510656512 : largeCheck 510656512 18 28 12903 4128 5024 = true := by decide +kernel
end MoebiusCert.Large


