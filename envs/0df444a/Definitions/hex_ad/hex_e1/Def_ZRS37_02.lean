-- Prove2me | Definitions.hex_ad.hex_e1.Def_ZRS37_02
-- name    : ZRS37_02
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:27:01.127701+00:00
-- url     : https://prove2.me/theorems/ade19708-ad67-5def-8a5b-c98a70b9c428
-- title:
--   RSBounds mobius003 port ZRS37_02
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0479.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_502530048 : largeCheck 502530048 18 28 12800 (-728) (-81) = true := by decide +kernel

theorem seg_502792192 : largeCheck 502792192 18 28 12803 (-81) (-269) = true := by decide +kernel

theorem seg_503054336 : largeCheck 503054336 18 28 12806 (-269) 348 = true := by decide +kernel
end MoebiusCert.Large


