-- Prove2me | Definitions.hex_c5.hex_47.Def_ZRS54_17
-- name    : ZRS54_17
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:41:26.603592+00:00
-- url     : https://prove2.me/theorems/c5472edd-dd01-514b-ab05-edbd27b2c037
-- title:
--   RSBounds mobius003 port ZRS54_17
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0701.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_735313920 : largeCheck 735313920 18 29 15483 1029 1187 = true := by decide +kernel

theorem seg_735576064 : largeCheck 735576064 18 29 15486 1187 936 = true := by decide +kernel

theorem seg_735838208 : largeCheck 735838208 18 29 15489 936 1051 = true := by decide +kernel
end MoebiusCert.Large


