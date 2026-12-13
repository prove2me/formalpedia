-- Prove2me | Definitions.hex_cb.hex_ca.Def_ZRS40_02
-- name    : ZRS40_02
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:30:50.550116+00:00
-- url     : https://prove2.me/theorems/cbcaced5-4974-5d17-b88e-2bc228e1f69a
-- title:
--   RSBounds mobius003 port ZRS40_02
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0517.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_542375936 : largeCheck 542375936 18 29 13297 5854 6178 = true := by decide +kernel

theorem seg_542638080 : largeCheck 542638080 18 29 13301 6178 5659 = true := by decide +kernel

theorem seg_542900224 : largeCheck 542900224 18 29 13304 5659 5911 = true := by decide +kernel
end MoebiusCert.Large


