-- Prove2me | Definitions.hex_0b.hex_5c.Def_ZRS56_18
-- name    : ZRS56_18
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:42:48.257738+00:00
-- url     : https://prove2.me/theorems/0b5cc268-80c9-5b3e-86b3-52eaed7b1772
-- title:
--   RSBounds mobius003 port ZRS56_18
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0723.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_759169024 : largeCheck 759169024 18 29 15732 4107 3444 = true := by decide +kernel
end MoebiusCert.Large


