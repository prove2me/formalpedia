-- Prove2me | Definitions.hex_60.hex_6a.Def_ZRS50_09
-- name    : ZRS50_09
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:33:51.218367+00:00
-- url     : https://prove2.me/theorems/606a28d7-8529-5f3d-a70f-692b5832a198
-- title:
--   RSBounds mobius003 port ZRS50_09
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0646.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_677904384 : largeCheck 677904384 18 29 14866 (-4336) (-4337) = true := by decide +kernel

theorem seg_678166528 : largeCheck 678166528 18 29 14869 (-4337) (-4330) = true := by decide +kernel

theorem seg_678428672 : largeCheck 678428672 18 29 14872 (-4330) (-4708) = true := by decide +kernel
end MoebiusCert.Large


