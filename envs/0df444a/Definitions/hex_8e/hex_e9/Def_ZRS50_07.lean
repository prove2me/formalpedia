-- Prove2me | Definitions.hex_8e.hex_e9.Def_ZRS50_07
-- name    : ZRS50_07
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:33:49.041889+00:00
-- url     : https://prove2.me/theorems/8ee9ae31-4b40-515b-b2fa-7ce541bce551
-- title:
--   RSBounds mobius003 port ZRS50_07
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0645.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_676593664 : largeCheck 676593664 18 29 14852 (-4103) (-4119) = true := by decide +kernel

theorem seg_676855808 : largeCheck 676855808 18 29 14855 (-4119) (-4679) = true := by decide +kernel

theorem seg_677117952 : largeCheck 677117952 18 29 14858 (-4679) (-4279) = true := by decide +kernel
end MoebiusCert.Large


