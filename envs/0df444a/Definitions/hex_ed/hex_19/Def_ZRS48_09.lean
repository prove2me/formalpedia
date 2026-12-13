-- Prove2me | Definitions.hex_ed.hex_19.Def_ZRS48_09
-- name    : ZRS48_09
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:32:22.633334+00:00
-- url     : https://prove2.me/theorems/ed19f1d3-57eb-5c55-b802-a8b38958a9d2
-- title:
--   RSBounds mobius003 port ZRS48_09
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0621.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_651689984 : largeCheck 651689984 18 29 14576 (-3491) (-3034) = true := by decide +kernel

theorem seg_651952128 : largeCheck 651952128 18 29 14579 (-3034) (-2575) = true := by decide +kernel

theorem seg_652214272 : largeCheck 652214272 18 29 14582 (-2575) (-2386) = true := by decide +kernel
end MoebiusCert.Large


