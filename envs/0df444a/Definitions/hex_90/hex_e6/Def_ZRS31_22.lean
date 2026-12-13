-- Prove2me | Definitions.hex_90.hex_e6.Def_ZRS31_22
-- name    : ZRS31_22
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:24:01.321767+00:00
-- url     : https://prove2.me/theorems/90e65358-87d1-5d41-9f8c-5763b8bdc9e7
-- title:
--   RSBounds mobius003 port ZRS31_22
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0415.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_435421184 : largeCheck 435421184 18 28 11914 (-1569) (-2186) = true := by decide +kernel

theorem seg_435683328 : largeCheck 435683328 18 28 11918 (-2186) (-1955) = true := by decide +kernel

theorem seg_435945472 : largeCheck 435945472 18 28 11922 (-1955) (-1712) = true := by decide +kernel
end MoebiusCert.Large


