-- Prove2me | Definitions.hex_35.hex_0c.Def_ZRS37_12
-- name    : ZRS37_12
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:27:33.847806+00:00
-- url     : https://prove2.me/theorems/350c5f54-be0e-5934-836e-352cba494a80
-- title:
--   RSBounds mobius003 port ZRS37_12
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0485.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_508821504 : largeCheck 508821504 18 28 12880 1716 2561 = true := by decide +kernel

theorem seg_509083648 : largeCheck 509083648 18 28 12883 2561 2623 = true := by decide +kernel

theorem seg_509345792 : largeCheck 509345792 18 28 12886 2623 2919 = true := by decide +kernel
end MoebiusCert.Large


