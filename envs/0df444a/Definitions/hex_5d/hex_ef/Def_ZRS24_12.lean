-- Prove2me | Definitions.hex_5d.hex_ef.Def_ZRS24_12
-- name    : ZRS24_12
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:17:07.675308+00:00
-- url     : https://prove2.me/theorems/5def1f7b-414a-54b1-985b-d089191a7f2b
-- title:
--   RSBounds mobius003 port ZRS24_12
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0317.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_332660736 : largeCheck 332660736 18 28 10414 2809 2197 = true := by decide +kernel

theorem seg_332922880 : largeCheck 332922880 18 28 10418 2197 2767 = true := by decide +kernel

theorem seg_333185024 : largeCheck 333185024 18 28 10422 2767 2997 = true := by decide +kernel
end MoebiusCert.Large


