-- Prove2me | Definitions.hex_0e.hex_32.Def_ZRS48_21
-- name    : ZRS48_21
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:33:17.479169+00:00
-- url     : https://prove2.me/theorems/0e3233d1-f4ae-582d-8ec2-bbfa125b0796
-- title:
--   RSBounds mobius003 port ZRS48_21
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0628.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_659292160 : largeCheck 659292160 18 29 14661 (-3817) (-4651) = true := by decide +kernel

theorem seg_659554304 : largeCheck 659554304 18 29 14664 (-4651) (-4898) = true := by decide +kernel
end MoebiusCert.Large


