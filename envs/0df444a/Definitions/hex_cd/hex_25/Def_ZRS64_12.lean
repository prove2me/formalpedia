-- Prove2me | Definitions.hex_cd.hex_25.Def_ZRS64_12
-- name    : ZRS64_12
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:48:46.429654+00:00
-- url     : https://prove2.me/theorems/cd25d950-5fc1-565d-921f-863735092561
-- title:
--   RSBounds mobius003 port ZRS64_12
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0817.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_856948736 : largeCheck 856948736 18 29 16715 (-2978) (-2284) = true := by decide +kernel

theorem seg_857210880 : largeCheck 857210880 18 29 16717 (-2284) (-2311) = true := by decide +kernel

theorem seg_857473024 : largeCheck 857473024 18 29 16720 (-2311) (-2131) = true := by decide +kernel
end MoebiusCert.Large


