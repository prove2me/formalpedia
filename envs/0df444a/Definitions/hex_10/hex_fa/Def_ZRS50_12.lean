-- Prove2me | Definitions.hex_10.hex_fa.Def_ZRS50_12
-- name    : ZRS50_12
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:35:15.369495+00:00
-- url     : https://prove2.me/theorems/10fa37eb-70bd-5032-be78-bf43bd836013
-- title:
--   RSBounds mobius003 port ZRS50_12
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0648.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_679739392 : largeCheck 679739392 18 29 14887 (-6166) (-5770) = true := by decide +kernel

theorem seg_680001536 : largeCheck 680001536 18 29 14889 (-5770) (-5155) = true := by decide +kernel

theorem seg_680263680 : largeCheck 680263680 18 29 14892 (-5155) (-5517) = true := by decide +kernel
end MoebiusCert.Large


