-- Prove2me | Definitions.hex_fb.hex_38.Def_ZRS35_04
-- name    : ZRS35_04
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:25:58.615993+00:00
-- url     : https://prove2.me/theorems/fb38732b-94a5-5396-887a-a81175ee533f
-- title:
--   RSBounds mobius003 port ZRS35_04
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0457.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_479723520 : largeCheck 479723520 18 28 12506 (-3190) (-3333) = true := by decide +kernel

theorem seg_479985664 : largeCheck 479985664 18 28 12509 (-3333) (-3393) = true := by decide +kernel

theorem seg_480247808 : largeCheck 480247808 18 28 12513 (-3393) (-2765) = true := by decide +kernel
end MoebiusCert.Large


