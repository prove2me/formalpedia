-- Prove2me | Definitions.hex_cf.hex_92.Def_ZRS62_17
-- name    : ZRS62_17
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:46:22.214976+00:00
-- url     : https://prove2.me/theorems/cf9239a8-a890-56e8-b72d-ddb36abfea01
-- title:
--   RSBounds mobius003 port ZRS62_17
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0794.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_832831488 : largeCheck 832831488 18 29 16478 363 387 = true := by decide +kernel

theorem seg_833093632 : largeCheck 833093632 18 29 16480 387 433 = true := by decide +kernel

theorem seg_833355776 : largeCheck 833355776 18 29 16483 433 397 = true := by decide +kernel
end MoebiusCert.Large


