-- Prove2me | Definitions.hex_4e.hex_0c.Def_ZRS29_12
-- name    : ZRS29_12
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:22:04.376616+00:00
-- url     : https://prove2.me/theorems/4e0cd837-9f34-5a1d-9e34-52d5dae2c042
-- title:
--   RSBounds mobius003 port ZRS29_12
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0384.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_402915328 : largeCheck 402915328 18 28 11461 (-822) (-1652) = true := by decide +kernel

theorem seg_403177472 : largeCheck 403177472 18 28 11465 (-1652) (-2296) = true := by decide +kernel

theorem seg_403439616 : largeCheck 403439616 18 28 11468 (-2296) (-2388) = true := by decide +kernel
end MoebiusCert.Large


