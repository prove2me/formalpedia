-- Prove2me | Definitions.hex_f2.hex_d4.Def_ZRS29_07
-- name    : ZRS29_07
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:21:59.312486+00:00
-- url     : https://prove2.me/theorems/f2d44e7b-3c61-5b6d-b1bf-7d729be8c552
-- title:
--   RSBounds mobius003 port ZRS29_07
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0381.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_399769600 : largeCheck 399769600 18 28 11416 (-1628) (-1521) = true := by decide +kernel

theorem seg_400031744 : largeCheck 400031744 18 28 11420 (-1521) (-1147) = true := by decide +kernel

theorem seg_400293888 : largeCheck 400293888 18 28 11424 (-1147) (-39) = true := by decide +kernel
end MoebiusCert.Large


