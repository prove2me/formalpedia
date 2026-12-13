-- Prove2me | Definitions.hex_d7.hex_02.Def_ZRS16_19
-- name    : ZRS16_19
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:16:07.934178+00:00
-- url     : https://prove2.me/theorems/d7028b30-7f4d-5109-a4a3-ddd8b1d55c74
-- title:
--   RSBounds mobius003 port ZRS16_19
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0215.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_225968128 : largeCheck 225968128 18 27 8583 3903 3988 = true := by decide +kernel

theorem seg_226230272 : largeCheck 226230272 18 27 8588 3988 4371 = true := by decide +kernel

theorem seg_226492416 : largeCheck 226492416 18 27 8593 4371 4553 = true := by decide +kernel
end MoebiusCert.Large


