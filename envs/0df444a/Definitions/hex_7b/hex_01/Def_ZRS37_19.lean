-- Prove2me | Definitions.hex_7b.hex_01.Def_ZRS37_19
-- name    : ZRS37_19
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:28:01.375695+00:00
-- url     : https://prove2.me/theorems/7b014e83-a90e-5330-a308-8834bde7d466
-- title:
--   RSBounds mobius003 port ZRS37_19
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0489.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_513277952 : largeCheck 513277952 18 28 12936 5066 5550 = true := by decide +kernel

theorem seg_513540096 : largeCheck 513540096 18 28 12939 5550 6272 = true := by decide +kernel

theorem seg_513802240 : largeCheck 513802240 18 28 12942 6272 5891 = true := by decide +kernel
end MoebiusCert.Large


