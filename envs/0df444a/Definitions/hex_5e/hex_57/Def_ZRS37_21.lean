-- Prove2me | Definitions.hex_5e.hex_57.Def_ZRS37_21
-- name    : ZRS37_21
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:28:02.770139+00:00
-- url     : https://prove2.me/theorems/5e575eff-c821-5af7-a7e9-9a1f355838d4
-- title:
--   RSBounds mobius003 port ZRS37_21
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0490.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_514588672 : largeCheck 514588672 18 28 12952 7085 7226 = true := by decide +kernel

theorem seg_514850816 : largeCheck 514850816 18 28 12956 7226 7316 = true := by decide +kernel
end MoebiusCert.Large


