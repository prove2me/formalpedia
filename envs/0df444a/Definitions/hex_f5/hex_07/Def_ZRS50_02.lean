-- Prove2me | Definitions.hex_f5.hex_07.Def_ZRS50_02
-- name    : ZRS50_02
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:33:22.430839+00:00
-- url     : https://prove2.me/theorems/f507d358-b6ad-53e9-92a4-7799ebd89798
-- title:
--   RSBounds mobius003 port ZRS50_02
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0642.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_673447936 : largeCheck 673447936 18 29 14817 (-5091) (-5086) = true := by decide +kernel

theorem seg_673710080 : largeCheck 673710080 18 29 14820 (-5086) (-4818) = true := by decide +kernel

theorem seg_673972224 : largeCheck 673972224 18 29 14823 (-4818) (-4801) = true := by decide +kernel
end MoebiusCert.Large


