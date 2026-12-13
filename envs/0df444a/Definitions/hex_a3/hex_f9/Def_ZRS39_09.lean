-- Prove2me | Definitions.hex_a3.hex_f9.Def_ZRS39_09
-- name    : ZRS39_09
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:29:00.0906+00:00
-- url     : https://prove2.me/theorems/a3f93a93-35d1-5b0f-bb49-542ca678a275
-- title:
--   RSBounds mobius003 port ZRS39_09
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0508.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_533200896 : largeCheck 533200896 18 28 13185 6723 6832 = true := by decide +kernel

theorem seg_533463040 : largeCheck 533463040 18 28 13188 6832 6835 = true := by decide +kernel

theorem seg_533725184 : largeCheck 533725184 18 28 13191 6835 7193 = true := by decide +kernel
end MoebiusCert.Large


