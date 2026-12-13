-- Prove2me | Definitions.hex_a6.hex_6d.Def_ZRS73_12
-- name    : ZRS73_12
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:58:36.843152+00:00
-- url     : https://prove2.me/theorems/a66d7f7c-51e2-5e0a-938c-6dd6b08574fa
-- title:
--   RSBounds mobius003 port ZRS73_12
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0935.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_980680704 : largeCheck 980680704 18 29 17881 5331 5480 = true := by decide +kernel

theorem seg_980942848 : largeCheck 980942848 18 29 17883 5480 5215 = true := by decide +kernel

theorem seg_981204992 : largeCheck 981204992 18 29 17886 5215 4290 = true := by decide +kernel
end MoebiusCert.Large


