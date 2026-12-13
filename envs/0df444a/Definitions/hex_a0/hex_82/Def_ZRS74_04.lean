-- Prove2me | Definitions.hex_a0.hex_82.Def_ZRS74_04
-- name    : ZRS74_04
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:59:34.704641+00:00
-- url     : https://prove2.me/theorems/a082669d-6bac-57f8-bf9e-4683c3bf3732
-- title:
--   RSBounds mobius003 port ZRS74_04
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0943.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_989331456 : largeCheck 989331456 18 29 17960 1770 2137 = true := by decide +kernel

theorem seg_989593600 : largeCheck 989593600 18 29 17962 2137 1585 = true := by decide +kernel

theorem seg_989855744 : largeCheck 989855744 18 29 17964 1585 1036 = true := by decide +kernel
end MoebiusCert.Large


