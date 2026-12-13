-- Prove2me | Definitions.hex_ca.hex_d5.Def_ZRS39_07
-- name    : ZRS39_07
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:28:57.666975+00:00
-- url     : https://prove2.me/theorems/cad541a3-6468-59ab-91aa-d2d85ee15e13
-- title:
--   RSBounds mobius003 port ZRS39_07
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0507.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_531890176 : largeCheck 531890176 18 28 13168 8130 8533 = true := by decide +kernel

theorem seg_532152320 : largeCheck 532152320 18 28 13172 8533 8714 = true := by decide +kernel

theorem seg_532414464 : largeCheck 532414464 18 28 13175 8714 8694 = true := by decide +kernel
end MoebiusCert.Large


