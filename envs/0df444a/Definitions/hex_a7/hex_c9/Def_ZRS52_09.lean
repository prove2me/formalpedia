-- Prove2me | Definitions.hex_a7.hex_c9.Def_ZRS52_09
-- name    : ZRS52_09
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:37:01.469481+00:00
-- url     : https://prove2.me/theorems/a7c92043-0853-559c-824f-b28d3290a02d
-- title:
--   RSBounds mobius003 port ZRS52_09
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0671.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_704118784 : largeCheck 704118784 18 29 15151 (-6839) (-7190) = true := by decide +kernel

theorem seg_704380928 : largeCheck 704380928 18 29 15154 (-7190) (-7472) = true := by decide +kernel

theorem seg_704643072 : largeCheck 704643072 18 29 15157 (-7472) (-7034) = true := by decide +kernel
end MoebiusCert.Large


