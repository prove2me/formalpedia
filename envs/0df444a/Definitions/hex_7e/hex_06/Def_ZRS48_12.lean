-- Prove2me | Definitions.hex_7e.hex_06.Def_ZRS48_12
-- name    : ZRS48_12
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:32:48.146261+00:00
-- url     : https://prove2.me/theorems/7e06d363-0284-5098-83b1-a8a16ffd416d
-- title:
--   RSBounds mobius003 port ZRS48_12
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0623.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_653524992 : largeCheck 653524992 18 29 14597 (-3450) (-3771) = true := by decide +kernel

theorem seg_653787136 : largeCheck 653787136 18 29 14600 (-3771) (-3716) = true := by decide +kernel

theorem seg_654049280 : largeCheck 654049280 18 29 14602 (-3716) (-3810) = true := by decide +kernel
end MoebiusCert.Large


