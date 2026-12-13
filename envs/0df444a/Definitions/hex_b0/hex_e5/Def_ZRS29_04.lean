-- Prove2me | Definitions.hex_b0.hex_e5.Def_ZRS29_04
-- name    : ZRS29_04
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:21:33.156556+00:00
-- url     : https://prove2.me/theorems/b0e5691d-594e-572e-8443-ced8ece79ff4
-- title:
--   RSBounds mobius003 port ZRS29_04
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0379.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_397934592 : largeCheck 397934592 18 28 11390 (-1609) (-1643) = true := by decide +kernel

theorem seg_398196736 : largeCheck 398196736 18 28 11394 (-1643) (-2088) = true := by decide +kernel

theorem seg_398458880 : largeCheck 398458880 18 28 11397 (-2088) (-638) = true := by decide +kernel
end MoebiusCert.Large


