-- Prove2me | Definitions.hex_70.hex_57.Def_ZRS40_04
-- name    : ZRS40_04
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:30:52.220921+00:00
-- url     : https://prove2.me/theorems/70573a25-206c-5717-9591-ec704df8d525
-- title:
--   RSBounds mobius003 port ZRS40_04
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0518.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_543686656 : largeCheck 543686656 18 29 13314 6016 6305 = true := by decide +kernel

theorem seg_543948800 : largeCheck 543948800 18 29 13317 6305 6358 = true := by decide +kernel

theorem seg_544210944 : largeCheck 544210944 18 29 13320 6358 6495 = true := by decide +kernel
end MoebiusCert.Large


