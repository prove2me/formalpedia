-- Prove2me | Definitions.hex_d0.hex_fd.Def_ZRS35_12
-- name    : ZRS35_12
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:26:28.749943+00:00
-- url     : https://prove2.me/theorems/d0fdf963-d650-54b0-9360-e6a54dc6c554
-- title:
--   RSBounds mobius003 port ZRS35_12
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0462.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_484704256 : largeCheck 484704256 18 28 12571 (-3526) (-3639) = true := by decide +kernel

theorem seg_484966400 : largeCheck 484966400 18 28 12574 (-3639) (-3710) = true := by decide +kernel

theorem seg_485228544 : largeCheck 485228544 18 28 12577 (-3710) (-3989) = true := by decide +kernel
end MoebiusCert.Large


