-- Prove2me | Definitions.hex_a3.hex_5e.Def_ZRS35_18
-- name    : ZRS35_18
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:26:54.166168+00:00
-- url     : https://prove2.me/theorems/a35e944e-c3b4-5539-8512-d84a0bc78824
-- title:
--   RSBounds mobius003 port ZRS35_18
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0465.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_488636416 : largeCheck 488636416 18 28 12622 (-3334) (-3471) = true := by decide +kernel
end MoebiusCert.Large


