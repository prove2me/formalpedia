-- Prove2me | Definitions.hex_26.hex_63.Def_ZRS60_07
-- name    : ZRS60_07
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:44:23.848926+00:00
-- url     : https://prove2.me/theorems/2663813b-efd5-5e37-a4c9-e177d3ca1272
-- title:
--   RSBounds mobius003 port ZRS60_07
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0764.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_801374208 : largeCheck 801374208 18 29 16164 569 335 = true := by decide +kernel

theorem seg_801636352 : largeCheck 801636352 18 29 16166 335 909 = true := by decide +kernel

theorem seg_801898496 : largeCheck 801898496 18 29 16169 909 681 = true := by decide +kernel
end MoebiusCert.Large


