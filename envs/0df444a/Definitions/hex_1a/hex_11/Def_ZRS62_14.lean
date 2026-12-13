-- Prove2me | Definitions.hex_1a.hex_11.Def_ZRS62_14
-- name    : ZRS62_14
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:46:20.327868+00:00
-- url     : https://prove2.me/theorems/1a116846-5872-59f5-9833-972dcb087f06
-- title:
--   RSBounds mobius003 port ZRS62_14
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0792.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_830996480 : largeCheck 830996480 18 29 16460 (-90) (-327) = true := by decide +kernel

theorem seg_831258624 : largeCheck 831258624 18 29 16462 (-327) (-220) = true := by decide +kernel

theorem seg_831520768 : largeCheck 831520768 18 29 16465 (-220) 221 = true := by decide +kernel
end MoebiusCert.Large


