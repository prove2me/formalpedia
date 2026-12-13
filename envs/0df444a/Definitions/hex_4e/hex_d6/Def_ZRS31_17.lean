-- Prove2me | Definitions.hex_4e.hex_d6.Def_ZRS31_17
-- name    : ZRS31_17
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:23:36.781202+00:00
-- url     : https://prove2.me/theorems/4ed69913-92d8-5bb6-8adb-55f90b3a43fa
-- title:
--   RSBounds mobius003 port ZRS31_17
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0412.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_432275456 : largeCheck 432275456 18 28 11871 (-1117) (-1595) = true := by decide +kernel

theorem seg_432537600 : largeCheck 432537600 18 28 11875 (-1595) (-1098) = true := by decide +kernel

theorem seg_432799744 : largeCheck 432799744 18 28 11878 (-1098) (-1244) = true := by decide +kernel
end MoebiusCert.Large


