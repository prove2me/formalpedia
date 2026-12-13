-- Prove2me | Definitions.hex_5e.hex_c5.Def_ZRS29_14
-- name    : ZRS29_14
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:22:05.423193+00:00
-- url     : https://prove2.me/theorems/5ec5af3b-4d2d-51b7-b977-dca49f7f6b6e
-- title:
--   RSBounds mobius003 port ZRS29_14
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0385.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_404226048 : largeCheck 404226048 18 28 11480 (-2210) (-2204) = true := by decide +kernel

theorem seg_404488192 : largeCheck 404488192 18 28 11483 (-2204) (-2243) = true := by decide +kernel

theorem seg_404750336 : largeCheck 404750336 18 28 11487 (-2243) (-2206) = true := by decide +kernel
end MoebiusCert.Large


