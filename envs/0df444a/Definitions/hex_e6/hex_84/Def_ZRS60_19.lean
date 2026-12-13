-- Prove2me | Definitions.hex_e6.hex_84.Def_ZRS60_19
-- name    : ZRS60_19
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:45:21.275338+00:00
-- url     : https://prove2.me/theorems/e6841066-c042-5aa1-ac40-700b29954e2c
-- title:
--   RSBounds mobius003 port ZRS60_19
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0771.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_808976384 : largeCheck 808976384 18 29 16240 (-563) (-750) = true := by decide +kernel

theorem seg_809238528 : largeCheck 809238528 18 29 16243 (-750) (-1048) = true := by decide +kernel

theorem seg_809500672 : largeCheck 809500672 18 29 16245 (-1048) (-1535) = true := by decide +kernel
end MoebiusCert.Large


