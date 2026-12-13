-- Prove2me | Definitions.hex_85.hex_74.Def_ZRS62_07
-- name    : ZRS62_07
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:45:51.899862+00:00
-- url     : https://prove2.me/theorems/857494ac-675e-5d3e-bac8-e6a3c270cd14
-- title:
--   RSBounds mobius003 port ZRS62_07
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0788.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_826540032 : largeCheck 826540032 18 29 16416 (-823) (-1145) = true := by decide +kernel

theorem seg_826802176 : largeCheck 826802176 18 29 16418 (-1145) (-1837) = true := by decide +kernel

theorem seg_827064320 : largeCheck 827064320 18 29 16421 (-1837) (-1371) = true := by decide +kernel
end MoebiusCert.Large


