-- Prove2me | Definitions.hex_41.hex_1e.Def_ZRS25_07
-- name    : ZRS25_07
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:18:36.149029+00:00
-- url     : https://prove2.me/theorems/411ee91a-4e08-5a64-8572-7524617ae969
-- title:
--   RSBounds mobius003 port ZRS25_07
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0328.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_344195072 : largeCheck 344195072 18 28 10593 1498 1578 = true := by decide +kernel

theorem seg_344457216 : largeCheck 344457216 18 28 10597 1578 1429 = true := by decide +kernel

theorem seg_344719360 : largeCheck 344719360 18 28 10601 1429 1570 = true := by decide +kernel
end MoebiusCert.Large


