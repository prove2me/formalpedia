-- Prove2me | Definitions.hex_ad.hex_89.Def_ZRS31_02
-- name    : ZRS31_02
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:22:58.974933+00:00
-- url     : https://prove2.me/theorems/ad893aa9-570a-54f1-8a82-9fe04e04c521
-- title:
--   RSBounds mobius003 port ZRS31_02
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0403.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_422838272 : largeCheck 422838272 18 28 11741 (-2218) (-2870) = true := by decide +kernel

theorem seg_423100416 : largeCheck 423100416 18 28 11745 (-2870) (-2836) = true := by decide +kernel

theorem seg_423362560 : largeCheck 423362560 18 28 11748 (-2836) (-3293) = true := by decide +kernel
end MoebiusCert.Large


