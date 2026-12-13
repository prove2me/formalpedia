-- Prove2me | Definitions.hex_8e.hex_1c.Def_ZRS33_19
-- name    : ZRS33_19
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:25:28.838081+00:00
-- url     : https://prove2.me/theorems/8e1ce1da-0614-5c73-a8d3-aeac45eae066
-- title:
--   RSBounds mobius003 port ZRS33_19
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0440.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_461897728 : largeCheck 461897728 18 28 12271 (-4506) (-5198) = true := by decide +kernel

theorem seg_462159872 : largeCheck 462159872 18 28 12275 (-5198) (-5043) = true := by decide +kernel

theorem seg_462422016 : largeCheck 462422016 18 28 12278 (-5043) (-5544) = true := by decide +kernel
end MoebiusCert.Large


