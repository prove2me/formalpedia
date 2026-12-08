-- Prove2me | Definitions.hex_81.hex_a8.Def_Common_Arithmetic_VojtaInequality_EffectiveForm_jump
-- name    : Common_Arithmetic_VojtaInequality_EffectiveForm_jump
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:07.706564+00:00
-- url     : https://prove2.me/theorems/81a802ae-5ab2-584f-8013-6abb777b9e7d
-- title:
--   Iterated jump of a function
-- statement:
--   Given $G$ and $b$, applies $G$ to $b$ a number of times equal to $G$ iterated 99 times at $b$.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:65 (identical copy shared by EffectiveFaltingsCosets.lean, SharpMordellConjecture.lean, UniformMordellCount.lean)

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
namespace Arithmetic.VojtaInequality.EffectiveForm
open MvPolynomial

def jump (G : ℕ → ℕ) (b : ℕ) : ℕ := G^[G^[99] b] b


