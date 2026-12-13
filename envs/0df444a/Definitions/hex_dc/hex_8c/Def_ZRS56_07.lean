-- Prove2me | Definitions.hex_dc.hex_8c.Def_ZRS56_07
-- name    : ZRS56_07
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:41:56.852355+00:00
-- url     : https://prove2.me/theorems/dc8c0152-58c3-5fd6-87f9-f125515880f7
-- title:
--   RSBounds mobius003 port ZRS56_07
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0717.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_752091136 : largeCheck 752091136 18 29 15659 2620 2332 = true := by decide +kernel

theorem seg_752353280 : largeCheck 752353280 18 29 15661 2332 2973 = true := by decide +kernel

theorem seg_752615424 : largeCheck 752615424 18 29 15664 2973 3080 = true := by decide +kernel
end MoebiusCert.Large


