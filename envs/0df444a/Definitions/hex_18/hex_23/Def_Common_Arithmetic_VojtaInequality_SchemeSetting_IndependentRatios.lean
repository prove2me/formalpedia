-- Prove2me | Definitions.hex_18.hex_23.Def_Common_Arithmetic_VojtaInequality_SchemeSetting_IndependentRatios
-- name    : Common_Arithmetic_VojtaInequality_SchemeSetting_IndependentRatios
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:57.64331+00:00
-- url     : https://prove2.me/theorems/18235d90-da4f-5f5e-9625-59139fdd8caa
-- title:
--   Independent ratios of forms
-- statement:
--   Holds when the first form is nonzero and the ratios of the other forms to it are algebraically independent over $k$.
-- source:
--   alpo.ge/statements_only, BombieriLangConjecture.lean:91 (identical copy shared by BombieriLangConjecture.lean, BombieriLangHeights.lean, BombieriLangHypersurface.lean)

import Mathlib
import Definitions.hex_96.hex_95.Def_Common_Arithmetic_VojtaInequality_SchemeSetting_PluriForm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
namespace Arithmetic.VojtaInequality.SchemeSetting
open MvPolynomial
variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]

def IndependentRatios (n m : ℕ) (ω : Fin (n + 1) → PluriForm k K n m) : Prop :=
  ω 0 ≠ 0 ∧ ∃ g : Fin n → K, AlgebraicIndependent k g ∧ ∀ i, ω i.succ = g i • ω 0


