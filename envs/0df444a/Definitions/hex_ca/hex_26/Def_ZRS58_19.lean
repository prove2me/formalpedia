-- Prove2me | Definitions.hex_ca.hex_26.Def_ZRS58_19
-- name    : ZRS58_19
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:43:55.401783+00:00
-- url     : https://prove2.me/theorems/ca269441-930a-580e-8012-8fb4ae8da23f
-- title:
--   RSBounds mobius003 port ZRS58_19
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0747.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_783810560 : largeCheck 783810560 18 29 15986 5012 5228 = true := by decide +kernel

theorem seg_784072704 : largeCheck 784072704 18 29 15988 5228 5658 = true := by decide +kernel

theorem seg_784334848 : largeCheck 784334848 18 29 15991 5658 6526 = true := by decide +kernel
end MoebiusCert.Large


