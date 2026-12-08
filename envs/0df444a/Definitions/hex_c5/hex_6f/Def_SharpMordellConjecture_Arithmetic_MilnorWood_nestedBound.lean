-- Prove2me | Definitions.hex_c5.hex_6f.Def_SharpMordellConjecture_Arithmetic_MilnorWood_nestedBound
-- name    : SharpMordellConjecture_Arithmetic_MilnorWood_nestedBound
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:32.184915+00:00
-- url     : https://prove2.me/theorems/c56f2028-763d-57d9-8b03-c32ed9b02dca
-- title:
--   Iterated explicit bound function
-- statement:
--   The $n$-fold iterate of a jump function on the naturals, applied to a bound built from the Ackermann function.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:72

import Mathlib
import Definitions.hex_81.hex_a8.Def_Common_Arithmetic_VojtaInequality_EffectiveForm_jump

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
namespace Arithmetic.MilnorWood

def nestedBound (n : ℕ) : ℕ → ℕ := Common.Arithmetic.VojtaInequality.EffectiveForm.jump^[n] fun b => ack (4 * b + 21) (b + 5)


