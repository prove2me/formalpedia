-- Prove2me | Definitions.hex_a8.hex_80.Def_ZRS25_22
-- name    : ZRS25_22
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:19:35.119456+00:00
-- url     : https://prove2.me/theorems/a880c1d6-f0ac-5afa-b287-39f12afee35e
-- title:
--   RSBounds mobius003 port ZRS25_22
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0337.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_353632256 : largeCheck 353632256 18 28 10737 3905 3639 = true := by decide +kernel

theorem seg_353894400 : largeCheck 353894400 18 28 10741 3639 3903 = true := by decide +kernel

theorem seg_354156544 : largeCheck 354156544 18 28 10745 3903 3468 = true := by decide +kernel
end MoebiusCert.Large


