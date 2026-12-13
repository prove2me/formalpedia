-- Prove2me | Definitions.hex_15.hex_4e.Def_ZRS54_09
-- name    : ZRS54_09
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:39:57.958611+00:00
-- url     : https://prove2.me/theorems/154e8563-0358-5954-97df-5fb9d2767822
-- title:
--   RSBounds mobius003 port ZRS54_09
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0696.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_730333184 : largeCheck 730333184 18 29 15431 (-711) (-711) = true := by decide +kernel

theorem seg_730595328 : largeCheck 730595328 18 29 15433 (-711) (-706) = true := by decide +kernel

theorem seg_730857472 : largeCheck 730857472 18 29 15436 (-706) (-18) = true := by decide +kernel
end MoebiusCert.Large


