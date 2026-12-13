-- Prove2me | Definitions.hex_a6.hex_29.Def_ZRS73_02
-- name    : ZRS73_02
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:58:05.706328+00:00
-- url     : https://prove2.me/theorems/a6293e54-2f9c-5ef9-8ae3-2d2f3a86b663
-- title:
--   RSBounds mobius003 port ZRS73_02
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0929.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_974389248 : largeCheck 974389248 18 29 17823 4498 4481 = true := by decide +kernel

theorem seg_974651392 : largeCheck 974651392 18 29 17826 4481 4616 = true := by decide +kernel

theorem seg_974913536 : largeCheck 974913536 18 29 17828 4616 4684 = true := by decide +kernel
end MoebiusCert.Large


