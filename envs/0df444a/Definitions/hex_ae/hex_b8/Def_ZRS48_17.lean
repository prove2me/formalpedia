-- Prove2me | Definitions.hex_ae.hex_b8.Def_ZRS48_17
-- name    : ZRS48_17
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:32:52.730124+00:00
-- url     : https://prove2.me/theorems/aeb8c926-6b81-5df5-b3d4-08f54a894a67
-- title:
--   RSBounds mobius003 port ZRS48_17
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0626.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_656670720 : largeCheck 656670720 18 29 14632 (-2977) (-3266) = true := by decide +kernel

theorem seg_656932864 : largeCheck 656932864 18 29 14635 (-3266) (-3749) = true := by decide +kernel

theorem seg_657195008 : largeCheck 657195008 18 29 14638 (-3749) (-3894) = true := by decide +kernel
end MoebiusCert.Large


