-- Prove2me | Definitions.hex_5f.hex_95.Def_ZRS29_19
-- name    : ZRS29_19
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:22:33.51094+00:00
-- url     : https://prove2.me/theorems/5f95f952-d560-5529-9856-7c399abea548
-- title:
--   RSBounds mobius003 port ZRS29_19
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0388.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_407371776 : largeCheck 407371776 18 28 11524 (-3386) (-3091) = true := by decide +kernel

theorem seg_407633920 : largeCheck 407633920 18 28 11528 (-3091) (-3150) = true := by decide +kernel

theorem seg_407896064 : largeCheck 407896064 18 28 11532 (-3150) (-2722) = true := by decide +kernel
end MoebiusCert.Large


