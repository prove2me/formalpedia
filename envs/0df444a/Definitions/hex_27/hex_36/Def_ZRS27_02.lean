-- Prove2me | Definitions.hex_27.hex_36.Def_ZRS27_02
-- name    : ZRS27_02
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:20:02.824773+00:00
-- url     : https://prove2.me/theorems/2736cfc8-2d18-5f76-83b9-27b47ec945c1
-- title:
--   RSBounds mobius003 port ZRS27_02
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0352.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_369360896 : largeCheck 369360896 18 28 10973 4424 4968 = true := by decide +kernel

theorem seg_369623040 : largeCheck 369623040 18 28 10977 4968 4687 = true := by decide +kernel

theorem seg_369885184 : largeCheck 369885184 18 28 10981 4687 4615 = true := by decide +kernel
end MoebiusCert.Large


