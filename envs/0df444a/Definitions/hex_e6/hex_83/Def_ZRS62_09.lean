-- Prove2me | Definitions.hex_e6.hex_83.Def_ZRS62_09
-- name    : ZRS62_09
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:45:53.732951+00:00
-- url     : https://prove2.me/theorems/e6839ac8-e98e-5f4a-a37b-c4280fbad638
-- title:
--   RSBounds mobius003 port ZRS62_09
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0789.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_827850752 : largeCheck 827850752 18 29 16429 (-1575) (-1288) = true := by decide +kernel

theorem seg_828112896 : largeCheck 828112896 18 29 16431 (-1288) (-1635) = true := by decide +kernel

theorem seg_828375040 : largeCheck 828375040 18 29 16434 (-1635) (-1708) = true := by decide +kernel
end MoebiusCert.Large


