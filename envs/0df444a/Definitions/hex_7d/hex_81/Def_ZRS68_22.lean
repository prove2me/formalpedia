-- Prove2me | Definitions.hex_7d.hex_81.Def_ZRS68_22
-- name    : ZRS68_22
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:53:13.253048+00:00
-- url     : https://prove2.me/theorems/7d818e6f-2033-526d-a5e1-2eb39fd4324d
-- title:
--   RSBounds mobius003 port ZRS68_22
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0875.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_917766144 : largeCheck 917766144 18 29 17298 5141 5523 = true := by decide +kernel

theorem seg_918028288 : largeCheck 918028288 18 29 17300 5523 5698 = true := by decide +kernel

theorem seg_918290432 : largeCheck 918290432 18 29 17303 5698 5396 = true := by decide +kernel
end MoebiusCert.Large


