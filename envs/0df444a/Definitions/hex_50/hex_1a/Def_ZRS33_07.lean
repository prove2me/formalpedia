-- Prove2me | Definitions.hex_50.hex_1a.Def_ZRS33_07
-- name    : ZRS33_07
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:24:32.374554+00:00
-- url     : https://prove2.me/theorems/501ae50a-e146-5494-b03c-753791bcb56c
-- title:
--   RSBounds mobius003 port ZRS33_07
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0433.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_454295552 : largeCheck 454295552 18 28 12170 (-4931) (-5013) = true := by decide +kernel

theorem seg_454557696 : largeCheck 454557696 18 28 12173 (-5013) (-5104) = true := by decide +kernel

theorem seg_454819840 : largeCheck 454819840 18 28 12177 (-5104) (-5423) = true := by decide +kernel
end MoebiusCert.Large


