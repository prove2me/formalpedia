-- Prove2me | Definitions.hex_61.hex_33.Def_ZRS54_07
-- name    : ZRS54_07
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:39:55.461167+00:00
-- url     : https://prove2.me/theorems/6133ef03-c397-58db-bacb-6f2967a51dd0
-- title:
--   RSBounds mobius003 port ZRS54_07
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0695.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_729022464 : largeCheck 729022464 18 29 15417 (-2598) (-1949) = true := by decide +kernel

theorem seg_729284608 : largeCheck 729284608 18 29 15420 (-1949) (-2200) = true := by decide +kernel

theorem seg_729546752 : largeCheck 729546752 18 29 15422 (-2200) (-1636) = true := by decide +kernel
end MoebiusCert.Large


