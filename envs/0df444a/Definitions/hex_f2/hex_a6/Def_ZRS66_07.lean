-- Prove2me | Definitions.hex_f2.hex_a6.Def_ZRS66_07
-- name    : ZRS66_07
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:49:44.982249+00:00
-- url     : https://prove2.me/theorems/f2a66584-b273-564d-a778-9f518d3161ac
-- title:
--   RSBounds mobius003 port ZRS66_07
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0840.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_881065984 : largeCheck 881065984 18 29 16948 2442 3630 = true := by decide +kernel

theorem seg_881328128 : largeCheck 881328128 18 29 16951 3630 3912 = true := by decide +kernel

theorem seg_881590272 : largeCheck 881590272 18 29 16953 3912 3580 = true := by decide +kernel
end MoebiusCert.Large


