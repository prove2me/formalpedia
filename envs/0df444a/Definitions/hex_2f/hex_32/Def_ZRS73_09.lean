-- Prove2me | Definitions.hex_2f.hex_32.Def_ZRS73_09
-- name    : ZRS73_09
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:58:34.904096+00:00
-- url     : https://prove2.me/theorems/2f3217f3-5a7d-5e43-8e80-94300db3d35e
-- title:
--   RSBounds mobius003 port ZRS73_09
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0933.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_978845696 : largeCheck 978845696 18 29 17864 5061 5013 = true := by decide +kernel

theorem seg_979107840 : largeCheck 979107840 18 29 17866 5013 4650 = true := by decide +kernel

theorem seg_979369984 : largeCheck 979369984 18 29 17869 4650 5177 = true := by decide +kernel
end MoebiusCert.Large


