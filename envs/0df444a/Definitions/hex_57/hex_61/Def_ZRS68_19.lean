-- Prove2me | Definitions.hex_57.hex_61.Def_ZRS68_19
-- name    : ZRS68_19
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:53:10.482306+00:00
-- url     : https://prove2.me/theorems/57612af6-58b5-5e5d-9b43-0ba20e4f93b0
-- title:
--   RSBounds mobius003 port ZRS68_19
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0873.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_915931136 : largeCheck 915931136 18 29 17280 4581 3928 = true := by decide +kernel

theorem seg_916193280 : largeCheck 916193280 18 29 17283 3928 4190 = true := by decide +kernel

theorem seg_916455424 : largeCheck 916455424 18 29 17285 4190 4297 = true := by decide +kernel
end MoebiusCert.Large


