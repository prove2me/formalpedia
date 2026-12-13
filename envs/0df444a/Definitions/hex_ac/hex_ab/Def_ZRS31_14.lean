-- Prove2me | Definitions.hex_ac.hex_ab.Def_ZRS31_14
-- name    : ZRS31_14
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:23:32.256524+00:00
-- url     : https://prove2.me/theorems/acab6c98-7ee7-5a98-bbd7-77ce67116e7e
-- title:
--   RSBounds mobius003 port ZRS31_14
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0410.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_430440448 : largeCheck 430440448 18 28 11846 (-1631) (-1150) = true := by decide +kernel

theorem seg_430702592 : largeCheck 430702592 18 28 11850 (-1150) (-1976) = true := by decide +kernel

theorem seg_430964736 : largeCheck 430964736 18 28 11853 (-1976) (-1975) = true := by decide +kernel
end MoebiusCert.Large


