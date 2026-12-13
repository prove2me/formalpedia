-- Prove2me | Definitions.hex_33.hex_7f.Def_ZRS27_12
-- name    : ZRS27_12
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:20:34.194712+00:00
-- url     : https://prove2.me/theorems/337fa6e3-3b59-5d39-8954-18fbae8e0509
-- title:
--   RSBounds mobius003 port ZRS27_12
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0358.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_375652352 : largeCheck 375652352 18 28 11066 3929 3968 = true := by decide +kernel

theorem seg_375914496 : largeCheck 375914496 18 28 11070 3968 3980 = true := by decide +kernel

theorem seg_376176640 : largeCheck 376176640 18 28 11074 3980 3541 = true := by decide +kernel
end MoebiusCert.Large


