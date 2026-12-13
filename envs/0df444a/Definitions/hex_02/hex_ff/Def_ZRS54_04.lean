-- Prove2me | Definitions.hex_02.hex_ff.Def_ZRS54_04
-- name    : ZRS54_04
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:39:29.411331+00:00
-- url     : https://prove2.me/theorems/02ff52ab-15ac-5160-aa57-78c2fd8decb3
-- title:
--   RSBounds mobius003 port ZRS54_04
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0693.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_727187456 : largeCheck 727187456 18 29 15397 (-3513) (-3583) = true := by decide +kernel

theorem seg_727449600 : largeCheck 727449600 18 29 15400 (-3583) (-3817) = true := by decide +kernel

theorem seg_727711744 : largeCheck 727711744 18 29 15403 (-3817) (-3340) = true := by decide +kernel
end MoebiusCert.Large


