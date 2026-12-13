-- Prove2me | Definitions.hex_96.hex_c5.Def_ZRS33_12
-- name    : ZRS33_12
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:24:58.694343+00:00
-- url     : https://prove2.me/theorems/96c56f7f-6659-58cc-adbc-6dacbc1d5392
-- title:
--   RSBounds mobius003 port ZRS33_12
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0436.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_457441280 : largeCheck 457441280 18 28 12212 (-7069) (-7411) = true := by decide +kernel

theorem seg_457703424 : largeCheck 457703424 18 28 12215 (-7411) (-6409) = true := by decide +kernel

theorem seg_457965568 : largeCheck 457965568 18 28 12219 (-6409) (-6522) = true := by decide +kernel
end MoebiusCert.Large


