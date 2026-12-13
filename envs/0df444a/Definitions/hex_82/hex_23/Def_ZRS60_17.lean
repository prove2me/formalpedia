-- Prove2me | Definitions.hex_82.hex_23.Def_ZRS60_17
-- name    : ZRS60_17
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:44:55.824298+00:00
-- url     : https://prove2.me/theorems/82231130-9dfc-5a40-ae9b-9b3ab42c1ec4
-- title:
--   RSBounds mobius003 port ZRS60_17
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0770.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_807665664 : largeCheck 807665664 18 29 16227 484 574 = true := by decide +kernel

theorem seg_807927808 : largeCheck 807927808 18 29 16230 574 912 = true := by decide +kernel

theorem seg_808189952 : largeCheck 808189952 18 29 16232 912 147 = true := by decide +kernel
end MoebiusCert.Large


