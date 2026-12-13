-- Prove2me | Definitions.hex_cd.hex_fe.Def_ZRS16_02
-- name    : ZRS16_02
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:15:05.891035+00:00
-- url     : https://prove2.me/theorems/cdfe5a83-4bf4-52fc-985f-82790d9e0a3a
-- title:
--   RSBounds mobius003 port ZRS16_02
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0205.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_215220224 : largeCheck 215220224 18 27 8376 2964 3088 = true := by decide +kernel

theorem seg_215482368 : largeCheck 215482368 18 27 8381 3088 3270 = true := by decide +kernel

theorem seg_215744512 : largeCheck 215744512 18 27 8386 3270 3125 = true := by decide +kernel
end MoebiusCert.Large


