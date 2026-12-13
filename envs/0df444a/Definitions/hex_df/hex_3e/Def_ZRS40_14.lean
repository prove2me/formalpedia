-- Prove2me | Definitions.hex_df.hex_3e.Def_ZRS40_14
-- name    : ZRS40_14
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:31:45.363852+00:00
-- url     : https://prove2.me/theorems/df3edbc6-e8e2-56b9-9677-c1453903a33d
-- title:
--   RSBounds mobius003 port ZRS40_14
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0524.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_549978112 : largeCheck 549978112 18 29 13390 5964 5398 = true := by decide +kernel

theorem seg_550240256 : largeCheck 550240256 18 29 13394 5398 5288 = true := by decide +kernel

theorem seg_550502400 : largeCheck 550502400 18 29 13397 5288 5340 = true := by decide +kernel
end MoebiusCert.Large


