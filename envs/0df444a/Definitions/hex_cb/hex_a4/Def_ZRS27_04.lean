-- Prove2me | Definitions.hex_cb.hex_a4.Def_ZRS27_04
-- name    : ZRS27_04
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:20:03.780897+00:00
-- url     : https://prove2.me/theorems/cba4e958-fc89-542c-9eb5-cd30be5c85a4
-- title:
--   RSBounds mobius003 port ZRS27_04
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0353.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_370671616 : largeCheck 370671616 18 28 10993 4414 4779 = true := by decide +kernel

theorem seg_370933760 : largeCheck 370933760 18 28 10997 4779 4941 = true := by decide +kernel

theorem seg_371195904 : largeCheck 371195904 18 28 11001 4941 4681 = true := by decide +kernel
end MoebiusCert.Large


