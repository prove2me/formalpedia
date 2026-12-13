-- Prove2me | Definitions.hex_2e.hex_4e.Def_ZRS69_02
-- name    : ZRS69_02
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:53:37.769729+00:00
-- url     : https://prove2.me/theorems/2e4e26c7-1f9f-5950-91b7-1f8d1a0dac47
-- title:
--   RSBounds mobius003 port ZRS69_02
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0877.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_919863296 : largeCheck 919863296 18 29 17318 5578 5262 = true := by decide +kernel

theorem seg_920125440 : largeCheck 920125440 18 29 17320 5262 4610 = true := by decide +kernel

theorem seg_920387584 : largeCheck 920387584 18 29 17322 4610 4674 = true := by decide +kernel
end MoebiusCert.Large


