-- Prove2me | Definitions.hex_bb.hex_ae.Def_ZRS73_21
-- name    : ZRS73_21
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:59:06.548381+00:00
-- url     : https://prove2.me/theorems/bbae303e-c91c-5b15-b267-7b0c9603b7e8
-- title:
--   RSBounds mobius003 port ZRS73_21
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0940.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_986447872 : largeCheck 986447872 18 29 17933 1881 1967 = true := by decide +kernel

theorem seg_986710016 : largeCheck 986710016 18 29 17936 1967 2032 = true := by decide +kernel
end MoebiusCert.Large


