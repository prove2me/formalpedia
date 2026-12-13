-- Prove2me | Definitions.hex_9e.hex_d4.Def_ZRS58_04
-- name    : ZRS58_04
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:42:55.096702+00:00
-- url     : https://prove2.me/theorems/9ed49c7d-f9b7-5207-98a7-e89c84efa097
-- title:
--   RSBounds mobius003 port ZRS58_04
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0738.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_774373376 : largeCheck 774373376 18 29 15889 5810 6053 = true := by decide +kernel

theorem seg_774635520 : largeCheck 774635520 18 29 15892 6053 6601 = true := by decide +kernel

theorem seg_774897664 : largeCheck 774897664 18 29 15894 6601 6648 = true := by decide +kernel
end MoebiusCert.Large


