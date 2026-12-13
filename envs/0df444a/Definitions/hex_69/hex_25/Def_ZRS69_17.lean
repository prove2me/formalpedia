-- Prove2me | Definitions.hex_69.hex_25.Def_ZRS69_17
-- name    : ZRS69_17
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:54:41.23164+00:00
-- url     : https://prove2.me/theorems/692523f4-cc75-52b8-b1f4-4a1347ae547c
-- title:
--   RSBounds mobius003 port ZRS69_17
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0886.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_929300480 : largeCheck 929300480 18 29 17406 8048 7873 = true := by decide +kernel

theorem seg_929562624 : largeCheck 929562624 18 29 17409 7873 8511 = true := by decide +kernel

theorem seg_929824768 : largeCheck 929824768 18 29 17411 8511 8338 = true := by decide +kernel
end MoebiusCert.Large


