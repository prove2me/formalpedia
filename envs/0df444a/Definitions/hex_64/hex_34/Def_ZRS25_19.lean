-- Prove2me | Definitions.hex_64.hex_34.Def_ZRS25_19
-- name    : ZRS25_19
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:19:31.827364+00:00
-- url     : https://prove2.me/theorems/64349aaa-b8cd-528a-8c49-6e0bdca6eca3
-- title:
--   RSBounds mobius003 port ZRS25_19
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0335.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_351797248 : largeCheck 351797248 18 28 10709 3433 4410 = true := by decide +kernel

theorem seg_352059392 : largeCheck 352059392 18 28 10713 4410 4228 = true := by decide +kernel

theorem seg_352321536 : largeCheck 352321536 18 28 10717 4228 4303 = true := by decide +kernel
end MoebiusCert.Large


