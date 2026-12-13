-- Prove2me | Definitions.hex_1f.hex_d3.Def_ZRS24_22
-- name    : ZRS24_22
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:18:02.121943+00:00
-- url     : https://prove2.me/theorems/1fd3bc29-479c-5114-9c98-e0d7a61821ee
-- title:
--   RSBounds mobius003 port ZRS24_22
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0323.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_338952192 : largeCheck 338952192 18 28 10512 3625 3138 = true := by decide +kernel

theorem seg_339214336 : largeCheck 339214336 18 28 10516 3138 3497 = true := by decide +kernel

theorem seg_339476480 : largeCheck 339476480 18 28 10520 3497 4077 = true := by decide +kernel
end MoebiusCert.Large


