-- Prove2me | Definitions.hex_9c.hex_45.Def_ZRS64_21
-- name    : ZRS64_21
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:49:15.155453+00:00
-- url     : https://prove2.me/theorems/9c45d1af-2bde-59b2-ab22-ecc123fc990e
-- title:
--   RSBounds mobius003 port ZRS64_21
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0822.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_862715904 : largeCheck 862715904 18 29 16771 522 94 = true := by decide +kernel

theorem seg_862978048 : largeCheck 862978048 18 29 16773 94 (-362) = true := by decide +kernel
end MoebiusCert.Large


