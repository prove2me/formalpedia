-- Prove2me | Definitions.hex_74.hex_c1.Def_ZRS33_21
-- name    : ZRS33_21
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:25:29.660188+00:00
-- url     : https://prove2.me/theorems/74c1a8cc-9510-5e81-a3a1-61e9f8160b96
-- title:
--   RSBounds mobius003 port ZRS33_21
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0441.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_463208448 : largeCheck 463208448 18 28 12289 (-5527) (-4919) = true := by decide +kernel

theorem seg_463470592 : largeCheck 463470592 18 28 12292 (-4919) (-4722) = true := by decide +kernel
end MoebiusCert.Large


