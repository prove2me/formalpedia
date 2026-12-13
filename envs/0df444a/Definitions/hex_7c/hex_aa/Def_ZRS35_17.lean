-- Prove2me | Definitions.hex_7c.hex_aa.Def_ZRS35_17
-- name    : ZRS35_17
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:26:33.698263+00:00
-- url     : https://prove2.me/theorems/7caa490e-2207-5e8a-b940-46a1034c6653
-- title:
--   RSBounds mobius003 port ZRS35_17
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0465.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_487849984 : largeCheck 487849984 18 28 12611 (-3184) (-3522) = true := by decide +kernel

theorem seg_488112128 : largeCheck 488112128 18 28 12615 (-3522) (-3729) = true := by decide +kernel

theorem seg_488374272 : largeCheck 488374272 18 28 12618 (-3729) (-3334) = true := by decide +kernel
end MoebiusCert.Large


