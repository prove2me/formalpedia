-- Prove2me | Definitions.hex_26.hex_7e.Def_ZRS68_14
-- name    : ZRS68_14
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:52:43.717637+00:00
-- url     : https://prove2.me/theorems/267e0a86-a231-583f-8c79-023d9851c04f
-- title:
--   RSBounds mobius003 port ZRS68_14
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0870.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_912785408 : largeCheck 912785408 18 29 17251 5024 4970 = true := by decide +kernel

theorem seg_913047552 : largeCheck 913047552 18 29 17253 4970 5871 = true := by decide +kernel

theorem seg_913309696 : largeCheck 913309696 18 29 17256 5871 6126 = true := by decide +kernel
end MoebiusCert.Large


