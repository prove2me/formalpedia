-- Prove2me | Definitions.hex_43.hex_de.Def_ZRS62_19
-- name    : ZRS62_19
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:46:24.207528+00:00
-- url     : https://prove2.me/theorems/43dede21-4634-5d4c-8991-fec0a2d92bb1
-- title:
--   RSBounds mobius003 port ZRS62_19
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0795.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_834142208 : largeCheck 834142208 18 29 16491 318 278 = true := by decide +kernel

theorem seg_834404352 : largeCheck 834404352 18 29 16493 278 22 = true := by decide +kernel

theorem seg_834666496 : largeCheck 834666496 18 29 16496 22 (-71) = true := by decide +kernel
end MoebiusCert.Large


