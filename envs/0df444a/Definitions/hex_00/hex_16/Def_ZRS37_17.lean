-- Prove2me | Definitions.hex_00.hex_16.Def_ZRS37_17
-- name    : ZRS37_17
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:28:00.847226+00:00
-- url     : https://prove2.me/theorems/00161455-f668-5607-a7cc-d8fda6182783
-- title:
--   RSBounds mobius003 port ZRS37_17
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0488.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_511967232 : largeCheck 511967232 18 28 12919 5133 5345 = true := by decide +kernel

theorem seg_512229376 : largeCheck 512229376 18 28 12923 5345 5256 = true := by decide +kernel

theorem seg_512491520 : largeCheck 512491520 18 28 12926 5256 5273 = true := by decide +kernel
end MoebiusCert.Large


