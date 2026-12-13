-- Prove2me | Definitions.hex_10.hex_08.Def_ZRS58_14
-- name    : ZRS58_14
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:43:50.557377+00:00
-- url     : https://prove2.me/theorems/10081b85-5100-5db2-a061-192043a6d92a
-- title:
--   RSBounds mobius003 port ZRS58_14
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0744.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_780664832 : largeCheck 780664832 18 29 15953 5161 4748 = true := by decide +kernel

theorem seg_780926976 : largeCheck 780926976 18 29 15956 4748 4461 = true := by decide +kernel

theorem seg_781189120 : largeCheck 781189120 18 29 15959 4461 4129 = true := by decide +kernel
end MoebiusCert.Large


