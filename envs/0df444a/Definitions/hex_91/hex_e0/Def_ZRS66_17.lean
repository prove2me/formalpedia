-- Prove2me | Definitions.hex_91.hex_e0.Def_ZRS66_17
-- name    : ZRS66_17
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:50:18.245664+00:00
-- url     : https://prove2.me/theorems/91e01cb5-af5c-5a84-9b9d-efe9f05a11d8
-- title:
--   RSBounds mobius003 port ZRS66_17
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0846.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_887357440 : largeCheck 887357440 18 29 17009 4281 3788 = true := by decide +kernel

theorem seg_887619584 : largeCheck 887619584 18 29 17011 3788 3016 = true := by decide +kernel

theorem seg_887881728 : largeCheck 887881728 18 29 17014 3016 3116 = true := by decide +kernel
end MoebiusCert.Large


