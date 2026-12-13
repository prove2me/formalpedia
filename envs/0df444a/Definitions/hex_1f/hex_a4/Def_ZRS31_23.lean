-- Prove2me | Definitions.hex_1f.hex_a4.Def_ZRS31_23
-- name    : ZRS31_23
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:23:59.177912+00:00
-- url     : https://prove2.me/theorems/1fa4e344-c9ec-5e3b-938b-92086810f38c
-- title:
--   RSBounds mobius003 port ZRS31_23
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0415.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_436207616 : largeCheck 436207616 18 28 11925 (-1712) (-1546) = true := by decide +kernel
end MoebiusCert.Large


