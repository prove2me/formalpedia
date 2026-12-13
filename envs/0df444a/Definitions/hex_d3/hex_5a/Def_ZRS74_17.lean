-- Prove2me | Definitions.hex_d3.hex_5a.Def_ZRS74_17
-- name    : ZRS74_17
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T02:01:39.316058+00:00
-- url     : https://prove2.me/theorems/d35a8d5a-8a37-53df-8f0e-f1d0f1c99646
-- title:
--   RSBounds mobius003 port ZRS74_17
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0951.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_997457920 : largeCheck 997457920 18 29 18033 (-340) (-253) = true := by decide +kernel

theorem seg_997720064 : largeCheck 997720064 18 29 18036 (-253) (-769) = true := by decide +kernel

theorem seg_997982208 : largeCheck 997982208 18 29 18038 (-769) (-841) = true := by decide +kernel
end MoebiusCert.Large


