-- Prove2me | Definitions.hex_b9.hex_a2.Def_ZRS37_04
-- name    : ZRS37_04
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:27:03.440575+00:00
-- url     : https://prove2.me/theorems/b9a28fe1-7e20-53d0-96b0-59e912cf35f0
-- title:
--   RSBounds mobius003 port ZRS37_04
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0480.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_503840768 : largeCheck 503840768 18 28 12816 (-742) (-538) = true := by decide +kernel

theorem seg_504102912 : largeCheck 504102912 18 28 12820 (-538) (-550) = true := by decide +kernel

theorem seg_504365056 : largeCheck 504365056 18 28 12823 (-550) 601 = true := by decide +kernel
end MoebiusCert.Large


