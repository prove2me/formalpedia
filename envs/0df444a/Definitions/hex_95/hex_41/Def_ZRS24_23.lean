-- Prove2me | Definitions.hex_95.hex_41.Def_ZRS24_23
-- name    : ZRS24_23
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:17:59.964932+00:00
-- url     : https://prove2.me/theorems/95411fd2-f885-573b-a9bd-1ee1822d79c1
-- title:
--   RSBounds mobius003 port ZRS24_23
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0323.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_339738624 : largeCheck 339738624 18 28 10524 4077 3634 = true := by decide +kernel
end MoebiusCert.Large


