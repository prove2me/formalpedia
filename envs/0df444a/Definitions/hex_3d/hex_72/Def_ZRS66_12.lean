-- Prove2me | Definitions.hex_3d.hex_72.Def_ZRS66_12
-- name    : ZRS66_12
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:50:12.595307+00:00
-- url     : https://prove2.me/theorems/3d72803a-db2d-5886-9e36-e6e167f32285
-- title:
--   RSBounds mobius003 port ZRS66_12
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0843.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_884211712 : largeCheck 884211712 18 29 16979 2925 3000 = true := by decide +kernel

theorem seg_884473856 : largeCheck 884473856 18 29 16981 3000 3766 = true := by decide +kernel

theorem seg_884736000 : largeCheck 884736000 18 29 16984 3766 3812 = true := by decide +kernel
end MoebiusCert.Large


