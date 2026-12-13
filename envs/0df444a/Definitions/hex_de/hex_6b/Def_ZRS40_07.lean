-- Prove2me | Definitions.hex_de.hex_6b.Def_ZRS40_07
-- name    : ZRS40_07
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:31:16.615268+00:00
-- url     : https://prove2.me/theorems/de6b57b1-7943-5212-82e9-b2062fe34522
-- title:
--   RSBounds mobius003 port ZRS40_07
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0520.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_545521664 : largeCheck 545521664 18 29 13336 5312 4953 = true := by decide +kernel

theorem seg_545783808 : largeCheck 545783808 18 29 13339 4953 5172 = true := by decide +kernel

theorem seg_546045952 : largeCheck 546045952 18 29 13342 5172 5465 = true := by decide +kernel
end MoebiusCert.Large


