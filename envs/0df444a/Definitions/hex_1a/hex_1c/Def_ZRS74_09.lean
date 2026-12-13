-- Prove2me | Definitions.hex_1a.hex_1c.Def_ZRS74_09
-- name    : ZRS74_09
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T02:00:00.631849+00:00
-- url     : https://prove2.me/theorems/1a1c39de-6c88-5110-8001-21ba0f862504
-- title:
--   RSBounds mobius003 port ZRS74_09
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0946.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_992477184 : largeCheck 992477184 18 29 17988 1757 1429 = true := by decide +kernel

theorem seg_992739328 : largeCheck 992739328 18 29 17990 1429 1213 = true := by decide +kernel

theorem seg_993001472 : largeCheck 993001472 18 29 17993 1213 1194 = true := by decide +kernel
end MoebiusCert.Large


