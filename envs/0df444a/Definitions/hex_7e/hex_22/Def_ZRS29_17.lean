-- Prove2me | Definitions.hex_7e.hex_22.Def_ZRS29_17
-- name    : ZRS29_17
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:22:30.836605+00:00
-- url     : https://prove2.me/theorems/7e22253c-1550-517c-b0a5-fa3029090a2c
-- title:
--   RSBounds mobius003 port ZRS29_17
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0387.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_406061056 : largeCheck 406061056 18 28 11506 (-2772) (-2662) = true := by decide +kernel

theorem seg_406323200 : largeCheck 406323200 18 28 11509 (-2662) (-2437) = true := by decide +kernel

theorem seg_406585344 : largeCheck 406585344 18 28 11513 (-2437) (-2428) = true := by decide +kernel
end MoebiusCert.Large


