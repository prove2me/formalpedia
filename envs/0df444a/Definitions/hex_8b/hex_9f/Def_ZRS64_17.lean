-- Prove2me | Definitions.hex_8b.hex_9f.Def_ZRS64_17
-- name    : ZRS64_17
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:49:13.000395+00:00
-- url     : https://prove2.me/theorems/8b9fedac-2e7e-54ba-be7a-260ec2011810
-- title:
--   RSBounds mobius003 port ZRS64_17
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0820.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_860094464 : largeCheck 860094464 18 29 16745 (-1675) (-1536) = true := by decide +kernel

theorem seg_860356608 : largeCheck 860356608 18 29 16748 (-1536) (-731) = true := by decide +kernel

theorem seg_860618752 : largeCheck 860618752 18 29 16751 (-731) (-1118) = true := by decide +kernel
end MoebiusCert.Large


