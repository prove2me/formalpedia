-- Prove2me | Definitions.hex_fa.hex_64.Def_ZRS24_17
-- name    : ZRS24_17
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:17:35.101252+00:00
-- url     : https://prove2.me/theorems/fa64895f-5259-5d36-b989-6e2e738afd5a
-- title:
--   RSBounds mobius003 port ZRS24_17
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0320.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_335806464 : largeCheck 335806464 18 28 10463 2070 2366 = true := by decide +kernel

theorem seg_336068608 : largeCheck 336068608 18 28 10467 2366 2833 = true := by decide +kernel

theorem seg_336330752 : largeCheck 336330752 18 28 10471 2833 2955 = true := by decide +kernel
end MoebiusCert.Large


