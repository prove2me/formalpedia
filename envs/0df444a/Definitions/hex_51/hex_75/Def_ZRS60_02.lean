-- Prove2me | Definitions.hex_51.hex_75.Def_ZRS60_02
-- name    : ZRS60_02
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:44:19.055448+00:00
-- url     : https://prove2.me/theorems/5175821e-515f-516b-b084-36708ff34579
-- title:
--   RSBounds mobius003 port ZRS60_02
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0761.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_798228480 : largeCheck 798228480 18 29 16132 299 (-418) = true := by decide +kernel

theorem seg_798490624 : largeCheck 798490624 18 29 16135 (-418) (-360) = true := by decide +kernel

theorem seg_798752768 : largeCheck 798752768 18 29 16137 (-360) 276 = true := by decide +kernel
end MoebiusCert.Large


