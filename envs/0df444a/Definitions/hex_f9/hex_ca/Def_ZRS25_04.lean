-- Prove2me | Definitions.hex_f9.hex_ca.Def_ZRS25_04
-- name    : ZRS25_04
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:18:32.429341+00:00
-- url     : https://prove2.me/theorems/f9cacf7e-905c-54a2-a2ca-8f0fdf309fcc
-- title:
--   RSBounds mobius003 port ZRS25_04
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0326.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_342360064 : largeCheck 342360064 18 28 10565 1787 2744 = true := by decide +kernel

theorem seg_342622208 : largeCheck 342622208 18 28 10569 2744 1964 = true := by decide +kernel

theorem seg_342884352 : largeCheck 342884352 18 28 10573 1964 1676 = true := by decide +kernel
end MoebiusCert.Large


