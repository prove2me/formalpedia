-- Prove2me | Definitions.hex_6d.hex_28.Def_ZRS73_14
-- name    : ZRS73_14
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:58:39.247516+00:00
-- url     : https://prove2.me/theorems/6d280773-97b4-536d-84eb-99cbaee716cb
-- title:
--   RSBounds mobius003 port ZRS73_14
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0936.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_981991424 : largeCheck 981991424 18 29 17893 4595 4326 = true := by decide +kernel

theorem seg_982253568 : largeCheck 982253568 18 29 17895 4326 4012 = true := by decide +kernel

theorem seg_982515712 : largeCheck 982515712 18 29 17898 4012 4081 = true := by decide +kernel
end MoebiusCert.Large


