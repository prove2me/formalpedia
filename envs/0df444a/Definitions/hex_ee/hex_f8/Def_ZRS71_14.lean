-- Prove2me | Definitions.hex_ee.hex_f8.Def_ZRS71_14
-- name    : ZRS71_14
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:57:30.633217+00:00
-- url     : https://prove2.me/theorems/eef8ee58-0f40-5355-aa4f-14f11fc1d4b3
-- title:
--   RSBounds mobius003 port ZRS71_14
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0910.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_954728448 : largeCheck 954728448 18 29 17643 4927 4742 = true := by decide +kernel

theorem seg_954990592 : largeCheck 954990592 18 29 17645 4742 4884 = true := by decide +kernel

theorem seg_955252736 : largeCheck 955252736 18 29 17647 4884 4860 = true := by decide +kernel
end MoebiusCert.Large


