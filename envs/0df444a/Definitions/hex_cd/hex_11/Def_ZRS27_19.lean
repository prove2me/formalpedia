-- Prove2me | Definitions.hex_cd.hex_11.Def_ZRS27_19
-- name    : ZRS27_19
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:21:03.120374+00:00
-- url     : https://prove2.me/theorems/cd11a9a8-671b-5ee8-b500-66269ecea4eb
-- title:
--   RSBounds mobius003 port ZRS27_19
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0362.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_380108800 : largeCheck 380108800 18 28 11132 1509 996 = true := by decide +kernel

theorem seg_380370944 : largeCheck 380370944 18 28 11136 996 980 = true := by decide +kernel

theorem seg_380633088 : largeCheck 380633088 18 28 11140 980 412 = true := by decide +kernel
end MoebiusCert.Large


