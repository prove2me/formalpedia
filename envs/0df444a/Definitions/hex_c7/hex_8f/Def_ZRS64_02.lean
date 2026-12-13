-- Prove2me | Definitions.hex_c7.hex_8f.Def_ZRS64_02
-- name    : ZRS64_02
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:47:52.571694+00:00
-- url     : https://prove2.me/theorems/c78f57ee-72eb-5d12-b037-77eb3f7eab69
-- title:
--   RSBounds mobius003 port ZRS64_02
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0811.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_850657280 : largeCheck 850657280 18 29 16653 (-157) 797 = true := by decide +kernel

theorem seg_850919424 : largeCheck 850919424 18 29 16656 797 1257 = true := by decide +kernel

theorem seg_851181568 : largeCheck 851181568 18 29 16658 1257 1100 = true := by decide +kernel
end MoebiusCert.Large


