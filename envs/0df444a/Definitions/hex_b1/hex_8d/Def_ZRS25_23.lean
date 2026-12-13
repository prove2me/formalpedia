-- Prove2me | Definitions.hex_b1.hex_8d.Def_ZRS25_23
-- name    : ZRS25_23
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:19:32.529702+00:00
-- url     : https://prove2.me/theorems/b18d6d25-4f0c-564a-85e7-1541d789e675
-- title:
--   RSBounds mobius003 port ZRS25_23
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0337.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_354418688 : largeCheck 354418688 18 28 10749 3468 3534 = true := by decide +kernel
end MoebiusCert.Large


