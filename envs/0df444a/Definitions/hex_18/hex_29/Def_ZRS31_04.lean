-- Prove2me | Definitions.hex_18.hex_29.Def_ZRS31_04
-- name    : ZRS31_04
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:23:00.877303+00:00
-- url     : https://prove2.me/theorems/18294a93-037c-5cfe-8090-81bfa2f31146
-- title:
--   RSBounds mobius003 port ZRS31_04
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0404.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_424148992 : largeCheck 424148992 18 28 11759 (-2703) (-3438) = true := by decide +kernel

theorem seg_424411136 : largeCheck 424411136 18 28 11763 (-3438) (-3621) = true := by decide +kernel

theorem seg_424673280 : largeCheck 424673280 18 28 11766 (-3621) (-4286) = true := by decide +kernel
end MoebiusCert.Large


