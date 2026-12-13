-- Prove2me | Definitions.hex_e4.hex_68.Def_ZRS71_07
-- name    : ZRS71_07
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:55:13.60835+00:00
-- url     : https://prove2.me/theorems/e46836b5-b759-5daf-985e-9299eface55d
-- title:
--   RSBounds mobius003 port ZRS71_07
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0906.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_950272000 : largeCheck 950272000 18 29 17601 5624 5596 = true := by decide +kernel

theorem seg_950534144 : largeCheck 950534144 18 29 17604 5596 5805 = true := by decide +kernel

theorem seg_950796288 : largeCheck 950796288 18 29 17606 5805 5311 = true := by decide +kernel
end MoebiusCert.Large


