-- Prove2me | Definitions.hex_ed.hex_0c.Def_ZRS52_17
-- name    : ZRS52_17
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:38:32.739144+00:00
-- url     : https://prove2.me/theorems/ed0c3786-5819-597d-baac-59c760b0831f
-- title:
--   RSBounds mobius003 port ZRS52_17
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0676.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_709099520 : largeCheck 709099520 18 29 15205 (-5851) (-6312) = true := by decide +kernel

theorem seg_709361664 : largeCheck 709361664 18 29 15207 (-6312) (-6358) = true := by decide +kernel

theorem seg_709623808 : largeCheck 709623808 18 29 15210 (-6358) (-5720) = true := by decide +kernel
end MoebiusCert.Large


