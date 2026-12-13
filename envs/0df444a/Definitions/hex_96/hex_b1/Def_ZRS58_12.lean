-- Prove2me | Definitions.hex_96.hex_b1.Def_ZRS58_12
-- name    : ZRS58_12
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:43:25.565203+00:00
-- url     : https://prove2.me/theorems/96b107e3-5915-5af6-859e-be8440e93d9c
-- title:
--   RSBounds mobius003 port ZRS58_12
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0743.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_779354112 : largeCheck 779354112 18 29 15940 6118 5690 = true := by decide +kernel

theorem seg_779616256 : largeCheck 779616256 18 29 15943 5690 5489 = true := by decide +kernel

theorem seg_779878400 : largeCheck 779878400 18 29 15945 5489 5713 = true := by decide +kernel
end MoebiusCert.Large


