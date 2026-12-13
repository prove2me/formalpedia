-- Prove2me | Definitions.hex_ee.hex_7b.Def_ZRS16_12
-- name    : ZRS16_12
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:15:37.50799+00:00
-- url     : https://prove2.me/theorems/ee7b3854-1bcd-55cc-95c0-c1122ca1420b
-- title:
--   RSBounds mobius003 port ZRS16_12
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0211.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_221511680 : largeCheck 221511680 18 27 8498 5796 5134 = true := by decide +kernel

theorem seg_221773824 : largeCheck 221773824 18 27 8503 5134 4853 = true := by decide +kernel

theorem seg_222035968 : largeCheck 222035968 18 27 8508 4853 4171 = true := by decide +kernel
end MoebiusCert.Large


