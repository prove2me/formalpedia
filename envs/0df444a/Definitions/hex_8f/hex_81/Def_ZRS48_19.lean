-- Prove2me | Definitions.hex_8f.hex_81.Def_ZRS48_19
-- name    : ZRS48_19
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:33:16.747045+00:00
-- url     : https://prove2.me/theorems/8f81f5c0-2dfb-5e9d-a413-9f66ad89d0e9
-- title:
--   RSBounds mobius003 port ZRS48_19
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0627.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_657981440 : largeCheck 657981440 18 29 14646 (-4030) (-3355) = true := by decide +kernel

theorem seg_658243584 : largeCheck 658243584 18 29 14649 (-3355) (-3561) = true := by decide +kernel

theorem seg_658505728 : largeCheck 658505728 18 29 14652 (-3561) (-3852) = true := by decide +kernel
end MoebiusCert.Large


