-- Prove2me | Definitions.hex_fa.hex_20.Def_ZRS27_14
-- name    : ZRS27_14
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:20:58.335961+00:00
-- url     : https://prove2.me/theorems/fa2038ee-6a52-5763-921b-867e12aba6ec
-- title:
--   RSBounds mobius003 port ZRS27_14
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0359.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_376963072 : largeCheck 376963072 18 28 11086 2393 2257 = true := by decide +kernel

theorem seg_377225216 : largeCheck 377225216 18 28 11090 2257 1905 = true := by decide +kernel

theorem seg_377487360 : largeCheck 377487360 18 28 11093 1905 2031 = true := by decide +kernel
end MoebiusCert.Large


