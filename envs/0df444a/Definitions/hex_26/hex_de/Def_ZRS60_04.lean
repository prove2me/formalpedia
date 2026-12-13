-- Prove2me | Definitions.hex_26.hex_de.Def_ZRS60_04
-- name    : ZRS60_04
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:44:20.900926+00:00
-- url     : https://prove2.me/theorems/26de9daa-f0fd-5a0b-98cd-6979411beac8
-- title:
--   RSBounds mobius003 port ZRS60_04
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0762.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_799539200 : largeCheck 799539200 18 29 16145 833 625 = true := by decide +kernel

theorem seg_799801344 : largeCheck 799801344 18 29 16148 625 1010 = true := by decide +kernel

theorem seg_800063488 : largeCheck 800063488 18 29 16150 1010 843 = true := by decide +kernel
end MoebiusCert.Large


