-- Prove2me | Definitions.hex_8b.hex_bc.Def_ZRS40_19
-- name    : ZRS40_19
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:31:51.205134+00:00
-- url     : https://prove2.me/theorems/8bbc3d9a-c306-59bd-b1d1-ec36e35a9bc7
-- title:
--   RSBounds mobius003 port ZRS40_19
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0527.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_553123840 : largeCheck 553123840 18 29 13429 3893 4152 = true := by decide +kernel

theorem seg_553385984 : largeCheck 553385984 18 29 13432 4152 4759 = true := by decide +kernel

theorem seg_553648128 : largeCheck 553648128 18 29 13435 4759 5211 = true := by decide +kernel
end MoebiusCert.Large


