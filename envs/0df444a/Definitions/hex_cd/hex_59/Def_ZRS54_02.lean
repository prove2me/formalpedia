-- Prove2me | Definitions.hex_cd.hex_59.Def_ZRS54_02
-- name    : ZRS54_02
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:39:28.034225+00:00
-- url     : https://prove2.me/theorems/cd59b164-7947-59d7-bb88-1776df29e58c
-- title:
--   RSBounds mobius003 port ZRS54_02
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0692.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_725876736 : largeCheck 725876736 18 29 15383 (-3301) (-3353) = true := by decide +kernel

theorem seg_726138880 : largeCheck 726138880 18 29 15386 (-3353) (-3266) = true := by decide +kernel

theorem seg_726401024 : largeCheck 726401024 18 29 15389 (-3266) (-3087) = true := by decide +kernel
end MoebiusCert.Large


