-- Prove2me | Definitions.hex_b8.hex_74.Def_ZRS48_07
-- name    : ZRS48_07
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:32:21.221501+00:00
-- url     : https://prove2.me/theorems/b874accf-b623-5aa7-a128-29bb25433629
-- title:
--   RSBounds mobius003 port ZRS48_07
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0620.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_650379264 : largeCheck 650379264 18 29 14561 (-3544) (-3171) = true := by decide +kernel

theorem seg_650641408 : largeCheck 650641408 18 29 14564 (-3171) (-3002) = true := by decide +kernel

theorem seg_650903552 : largeCheck 650903552 18 29 14567 (-3002) (-3616) = true := by decide +kernel
end MoebiusCert.Large


