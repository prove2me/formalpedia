-- Prove2me | Definitions.hex_98.hex_80.Def_BombieriLangHeights_Arithmetic_VojtaInequality_EffectiveForm_PairBounded
-- name    : BombieriLangHeights_Arithmetic_VojtaInequality_EffectiveForm_PairBounded
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:43:44.718246+00:00
-- url     : https://prove2.me/theorems/98807127-39e5-575a-8e59-e1c22cecae4e
-- title:
--   Bounded pair data
-- statement:
--   Holds when the dimension and number of polynomials fit within $g$, the coordinates form algebraically independent size-bounded data, and the polynomials are bounded.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:122

import Mathlib
import Definitions.hex_6b.hex_4e.Def_BombieriLangHeights_AbcStatement_Pair
import Definitions.hex_e5.hex_7f.Def_Common_Arithmetic_VojtaInequality_EffectiveForm_AlgOfSize

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights
noncomputable section
namespace Arithmetic.VojtaInequality.EffectiveForm
open AbcStatement NumberField Height MvPolynomial Module

def PairBounded (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) : Prop :=
  P.M + P.r ≤ g ∧ AlgebraicIndependent ℚ (P.x ∘ T) ∧ (∀ b, Common.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize g (P.x ∘ T) (P.x b)) ∧ ∀ j, Common.Arithmetic.VojtaInequality.EffectiveForm.Bounded g (P.g j)


