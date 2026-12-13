-- Prove2me | Definitions.hex_c1.hex_61.Def_ZRS25_17
-- name    : ZRS25_17
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:19:30.154616+00:00
-- url     : https://prove2.me/theorems/c161f2ce-b5a0-5232-8fbc-d4b8a1d72c9d
-- title:
--   RSBounds mobius003 port ZRS25_17
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0334.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_350486528 : largeCheck 350486528 18 28 10689 2818 3797 = true := by decide +kernel

theorem seg_350748672 : largeCheck 350748672 18 28 10693 3797 4076 = true := by decide +kernel

theorem seg_351010816 : largeCheck 351010816 18 28 10697 4076 3522 = true := by decide +kernel
end MoebiusCert.Large


