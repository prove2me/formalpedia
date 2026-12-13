-- Prove2me | Definitions.hex_b3.hex_17.Def_ZRS35_14
-- name    : ZRS35_14
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:26:30.585019+00:00
-- url     : https://prove2.me/theorems/b3173845-14dc-5734-ae88-5ecb28fa66ad
-- title:
--   RSBounds mobius003 port ZRS35_14
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0463.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_486014976 : largeCheck 486014976 18 28 12588 (-4027) (-4059) = true := by decide +kernel

theorem seg_486277120 : largeCheck 486277120 18 28 12591 (-4059) (-3678) = true := by decide +kernel

theorem seg_486539264 : largeCheck 486539264 18 28 12594 (-3678) (-4501) = true := by decide +kernel
end MoebiusCert.Large


