-- Prove2me | Definitions.hex_70.hex_fc.Def_ZRS31_07
-- name    : ZRS31_07
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:23:03.306037+00:00
-- url     : https://prove2.me/theorems/70fc1645-ffab-568a-8131-cd6923cdabe9
-- title:
--   RSBounds mobius003 port ZRS31_07
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0406.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_425984000 : largeCheck 425984000 18 28 11785 (-3980) (-3686) = true := by decide +kernel

theorem seg_426246144 : largeCheck 426246144 18 28 11788 (-3686) (-3476) = true := by decide +kernel

theorem seg_426508288 : largeCheck 426508288 18 28 11792 (-3476) (-3666) = true := by decide +kernel
end MoebiusCert.Large


