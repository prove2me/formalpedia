-- Prove2me | Definitions.hex_79.hex_12.Def_ZRS48_02
-- name    : ZRS48_02
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:32:15.977621+00:00
-- url     : https://prove2.me/theorems/79120b02-30ee-5a3c-84a9-fbca7d04d910
-- title:
--   RSBounds mobius003 port ZRS48_02
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0617.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_647233536 : largeCheck 647233536 18 29 14526 (-2237) (-2166) = true := by decide +kernel

theorem seg_647495680 : largeCheck 647495680 18 29 14529 (-2166) (-2308) = true := by decide +kernel

theorem seg_647757824 : largeCheck 647757824 18 29 14532 (-2308) (-1981) = true := by decide +kernel
end MoebiusCert.Large


