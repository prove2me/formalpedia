-- Prove2me | Definitions.hex_de.hex_2f.Def_ZRS31_09
-- name    : ZRS31_09
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:23:05.733165+00:00
-- url     : https://prove2.me/theorems/de2ff304-8acf-5e9f-8f7f-b6713d8b3926
-- title:
--   RSBounds mobius003 port ZRS31_09
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0407.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_427294720 : largeCheck 427294720 18 28 11803 (-2927) (-3321) = true := by decide +kernel

theorem seg_427556864 : largeCheck 427556864 18 28 11806 (-3321) (-3099) = true := by decide +kernel

theorem seg_427819008 : largeCheck 427819008 18 28 11810 (-3099) (-3657) = true := by decide +kernel
end MoebiusCert.Large


