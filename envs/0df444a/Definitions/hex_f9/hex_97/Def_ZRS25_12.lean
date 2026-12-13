-- Prove2me | Definitions.hex_f9.hex_97.Def_ZRS25_12
-- name    : ZRS25_12
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:19:01.812176+00:00
-- url     : https://prove2.me/theorems/f99795f4-ac26-54ad-bf87-efd94b974553
-- title:
--   RSBounds mobius003 port ZRS25_12
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0331.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_347340800 : largeCheck 347340800 18 28 10641 2782 2703 = true := by decide +kernel

theorem seg_347602944 : largeCheck 347602944 18 28 10645 2703 3305 = true := by decide +kernel

theorem seg_347865088 : largeCheck 347865088 18 28 10649 3305 3839 = true := by decide +kernel
end MoebiusCert.Large


