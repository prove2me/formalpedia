-- Prove2me | Definitions.hex_de.hex_3e.Def_ZRS54_12
-- name    : ZRS54_12
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:40:59.122147+00:00
-- url     : https://prove2.me/theorems/de3e8a59-c90a-56ac-bd7b-b1037c8bc3a9
-- title:
--   RSBounds mobius003 port ZRS54_12
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0698.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_732168192 : largeCheck 732168192 18 29 15450 (-241) (-221) = true := by decide +kernel

theorem seg_732430336 : largeCheck 732430336 18 29 15453 (-221) 170 = true := by decide +kernel

theorem seg_732692480 : largeCheck 732692480 18 29 15455 170 529 = true := by decide +kernel
end MoebiusCert.Large


