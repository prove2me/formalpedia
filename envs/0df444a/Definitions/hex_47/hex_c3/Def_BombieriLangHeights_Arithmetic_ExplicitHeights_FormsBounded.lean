-- Prove2me | Definitions.hex_47.hex_c3.Def_BombieriLangHeights_Arithmetic_ExplicitHeights_FormsBounded
-- name    : BombieriLangHeights_Arithmetic_ExplicitHeights_FormsBounded
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:32.992677+00:00
-- url     : https://prove2.me/theorems/47c37cfa-eb48-5e5e-81bf-0f2f5b11d516
-- title:
--   Bounded logarithmic forms
-- statement:
--   Holds when a pair is bounded and forms divided by powers of the logarithmic Jacobian are quotients of bounded size.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:135

import Mathlib
import Definitions.hex_e0.hex_d4.Def_BombieriLangHeights_AbcStatement_Pair_logJacobian
import Definitions.hex_98.hex_80.Def_BombieriLangHeights_Arithmetic_VojtaInequality_EffectiveForm_PairBounded
import Definitions.hex_23.hex_46.Def_Common_Arithmetic_VojtaInequality_EffectiveForm_QuotOfSize

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights
noncomputable section
namespace Arithmetic.ExplicitHeights
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.VojtaInequality Arithmetic.VojtaInequality.EffectiveForm

def FormsBounded (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) : Prop :=
  PairBounded g P T ∧ m + k + N ≤ g ∧ ∀ i, Common.Arithmetic.VojtaInequality.EffectiveForm.QuotOfSize g P.x (f i / P.logJacobian (P.x ∘ T) ^ m)


