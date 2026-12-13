-- Prove2me | Definitions.hex_43.hex_ca.Def_ZRS56_04
-- name    : ZRS56_04
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:41:54.073786+00:00
-- url     : https://prove2.me/theorems/43ca7a17-7b37-5dbe-8ef9-dbc63759c4a5
-- title:
--   RSBounds mobius003 port ZRS56_04
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0715.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_750256128 : largeCheck 750256128 18 29 15640 1930 2352 = true := by decide +kernel

theorem seg_750518272 : largeCheck 750518272 18 29 15642 2352 2920 = true := by decide +kernel

theorem seg_750780416 : largeCheck 750780416 18 29 15645 2920 2991 = true := by decide +kernel
end MoebiusCert.Large


