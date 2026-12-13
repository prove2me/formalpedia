-- Prove2me | Definitions.hex_02.hex_50.Def_ZRS35_09
-- name    : ZRS35_09
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:26:04.005153+00:00
-- url     : https://prove2.me/theorems/0250861f-ccd1-5277-8e85-0df839147c80
-- title:
--   RSBounds mobius003 port ZRS35_09
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0460.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_482869248 : largeCheck 482869248 18 28 12547 (-1636) (-1808) = true := by decide +kernel

theorem seg_483131392 : largeCheck 483131392 18 28 12550 (-1808) (-1993) = true := by decide +kernel

theorem seg_483393536 : largeCheck 483393536 18 28 12554 (-1993) (-2131) = true := by decide +kernel
end MoebiusCert.Large


