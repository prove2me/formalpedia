-- Prove2me | solution 1 for SZ.rec2_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T20:43:32.304847+00:00
-- url     : https://prove2.me/submissions/fefca33a-dccd-4b23-9c75-b2a03dbb5631

import Definitions.hex_87.hex_e1.Def_SZ_Defs
import Mathlib.Tactic.LinearCombination
import Definitions.hex_86.hex_e5.Def_SZ_Trace

set_option autoImplicit false
open SZ
namespace SZ
theorem _root_.solution (A B t₀ t₁ : ℤ) : rec2 A B t₀ t₁ 0 = t₀ := rfl
end SZ
