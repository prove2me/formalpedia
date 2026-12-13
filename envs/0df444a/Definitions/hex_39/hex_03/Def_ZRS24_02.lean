-- Prove2me | Definitions.hex_39.hex_03.Def_ZRS24_02
-- name    : ZRS24_02
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:16:36.645481+00:00
-- url     : https://prove2.me/theorems/3903c278-0783-517a-8ddf-5ab026b55477
-- title:
--   RSBounds mobius003 port ZRS24_02
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0311.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_326369280 : largeCheck 326369280 18 28 10315 (-249) (-453) = true := by decide +kernel

theorem seg_326631424 : largeCheck 326631424 18 28 10319 (-453) 267 = true := by decide +kernel

theorem seg_326893568 : largeCheck 326893568 18 28 10323 267 42 = true := by decide +kernel
end MoebiusCert.Large


