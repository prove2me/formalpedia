-- Prove2me | Definitions.hex_ad.hex_42.Def_ZRS27_17
-- name    : ZRS27_17
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:21:01.275198+00:00
-- url     : https://prove2.me/theorems/ad420028-9035-5d5e-afd5-2becbc243d07
-- title:
--   RSBounds mobius003 port ZRS27_17
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0361.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_378798080 : largeCheck 378798080 18 28 11113 2325 2295 = true := by decide +kernel

theorem seg_379060224 : largeCheck 379060224 18 28 11117 2295 1827 = true := by decide +kernel

theorem seg_379322368 : largeCheck 379322368 18 28 11120 1827 1740 = true := by decide +kernel
end MoebiusCert.Large


