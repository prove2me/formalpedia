-- Prove2me | Definitions.hex_23.hex_6c.Def_ZRS29_02
-- name    : ZRS29_02
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:21:31.937385+00:00
-- url     : https://prove2.me/theorems/236cc7cd-2471-5c0c-a3e9-198420b40af2
-- title:
--   RSBounds mobius003 port ZRS29_02
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0378.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_396623872 : largeCheck 396623872 18 28 11371 (-982) (-553) = true := by decide +kernel

theorem seg_396886016 : largeCheck 396886016 18 28 11375 (-553) (-153) = true := by decide +kernel

theorem seg_397148160 : largeCheck 397148160 18 28 11379 (-153) (-303) = true := by decide +kernel
end MoebiusCert.Large


