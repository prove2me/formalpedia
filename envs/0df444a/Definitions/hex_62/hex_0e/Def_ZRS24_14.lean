-- Prove2me | Definitions.hex_62.hex_0e.Def_ZRS24_14
-- name    : ZRS24_14
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:17:31.219269+00:00
-- url     : https://prove2.me/theorems/620e9540-5c2f-553e-958d-ef0ceb7960cc
-- title:
--   RSBounds mobius003 port ZRS24_14
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0318.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_333971456 : largeCheck 333971456 18 28 10434 2364 2270 = true := by decide +kernel

theorem seg_334233600 : largeCheck 334233600 18 28 10439 2270 1969 = true := by decide +kernel

theorem seg_334495744 : largeCheck 334495744 18 28 10443 1969 1399 = true := by decide +kernel
end MoebiusCert.Large


