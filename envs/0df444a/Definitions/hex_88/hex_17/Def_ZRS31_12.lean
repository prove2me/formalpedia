-- Prove2me | Definitions.hex_88.hex_17.Def_ZRS31_12
-- name    : ZRS31_12
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:23:31.097012+00:00
-- url     : https://prove2.me/theorems/8817e83c-ef48-5859-8cad-1a8e46f70b61
-- title:
--   RSBounds mobius003 port ZRS31_12
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0409.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_429129728 : largeCheck 429129728 18 28 11828 (-3520) (-2952) = true := by decide +kernel

theorem seg_429391872 : largeCheck 429391872 18 28 11832 (-2952) (-3098) = true := by decide +kernel

theorem seg_429654016 : largeCheck 429654016 18 28 11835 (-3098) (-2216) = true := by decide +kernel
end MoebiusCert.Large


