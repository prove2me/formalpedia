-- Prove2me | Definitions.hex_f9.hex_64.Def_ZRS27_09
-- name    : ZRS27_09
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:20:30.501306+00:00
-- url     : https://prove2.me/theorems/f964df4a-bd05-5277-8a18-b186c2007c5d
-- title:
--   RSBounds mobius003 port ZRS27_09
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0356.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_373817344 : largeCheck 373817344 18 28 11039 5256 4786 = true := by decide +kernel

theorem seg_374079488 : largeCheck 374079488 18 28 11043 4786 4909 = true := by decide +kernel

theorem seg_374341632 : largeCheck 374341632 18 28 11047 4909 4894 = true := by decide +kernel
end MoebiusCert.Large


