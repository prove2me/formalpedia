-- Prove2me | Definitions.hex_15.hex_c2.Def_ZRS52_02
-- name    : ZRS52_02
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:36:08.902598+00:00
-- url     : https://prove2.me/theorems/15c21883-e2ba-51ad-8ab3-7149cf54861e
-- title:
--   RSBounds mobius003 port ZRS52_02
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0667.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_699662336 : largeCheck 699662336 18 29 15103 (-5580) (-5162) = true := by decide +kernel

theorem seg_699924480 : largeCheck 699924480 18 29 15106 (-5162) (-5189) = true := by decide +kernel

theorem seg_700186624 : largeCheck 700186624 18 29 15109 (-5189) (-5496) = true := by decide +kernel
end MoebiusCert.Large


