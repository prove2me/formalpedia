-- Prove2me | Definitions.hex_20.hex_89.Def_ZRS29_09
-- name    : ZRS29_09
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:22:01.150902+00:00
-- url     : https://prove2.me/theorems/2089abef-8d7a-5030-ab0e-2adff27912df
-- title:
--   RSBounds mobius003 port ZRS29_09
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0382.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_401080320 : largeCheck 401080320 18 28 11435 (-1236) (-885) = true := by decide +kernel

theorem seg_401342464 : largeCheck 401342464 18 28 11439 (-885) (-898) = true := by decide +kernel

theorem seg_401604608 : largeCheck 401604608 18 28 11442 (-898) (-1298) = true := by decide +kernel
end MoebiusCert.Large


