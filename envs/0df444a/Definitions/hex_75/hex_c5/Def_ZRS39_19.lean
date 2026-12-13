-- Prove2me | Definitions.hex_75.hex_c5.Def_ZRS39_19
-- name    : ZRS39_19
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:29:30.569225+00:00
-- url     : https://prove2.me/theorems/75c5c7d9-4e55-5473-8a7a-5c7586c257c6
-- title:
--   RSBounds mobius003 port ZRS39_19
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0514.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_539492352 : largeCheck 539492352 18 29 13262 7267 7075 = true := by decide +kernel

theorem seg_539754496 : largeCheck 539754496 18 29 13265 7075 6945 = true := by decide +kernel

theorem seg_540016640 : largeCheck 540016640 18 29 13269 6945 6381 = true := by decide +kernel
end MoebiusCert.Large


