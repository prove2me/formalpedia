-- Prove2me | Definitions.hex_ae.hex_ee.Def_ZRS64_19
-- name    : ZRS64_19
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:49:15.141925+00:00
-- url     : https://prove2.me/theorems/aeeed03d-8c30-5dd4-a0fd-ef210e529450
-- title:
--   RSBounds mobius003 port ZRS64_19
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0821.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_861405184 : largeCheck 861405184 18 29 16758 (-700) (-635) = true := by decide +kernel

theorem seg_861667328 : largeCheck 861667328 18 29 16761 (-635) 168 = true := by decide +kernel

theorem seg_861929472 : largeCheck 861929472 18 29 16763 168 758 = true := by decide +kernel
end MoebiusCert.Large


