-- Prove2me | Definitions.hex_d8.hex_91.Def_ZRS50_19
-- name    : ZRS50_19
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:36:06.798512+00:00
-- url     : https://prove2.me/theorems/d8911713-d5b7-5a1f-849a-b974ff481f30
-- title:
--   RSBounds mobius003 port ZRS50_19
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0652.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_684195840 : largeCheck 684195840 18 29 14935 (-2943) (-2881) = true := by decide +kernel

theorem seg_684457984 : largeCheck 684457984 18 29 14938 (-2881) (-3054) = true := by decide +kernel

theorem seg_684720128 : largeCheck 684720128 18 29 14941 (-3054) (-3404) = true := by decide +kernel
end MoebiusCert.Large


