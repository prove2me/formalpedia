-- Prove2me | Definitions.hex_8f.hex_df.Def_BombieriLangHeights_Arithmetic_ExplicitHeights_LangBound
-- name    : BombieriLangHeights_Arithmetic_ExplicitHeights_LangBound
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:48:21.789735+00:00
-- url     : https://prove2.me/theorems/8fdf0a82-6187-58d6-be1f-aa24060503b4
-- title:
--   Effective Lang bound
-- statement:
--   A predicate asserting, for bounded pairs and forms satisfying a condition, that specialisations over number fields are either exceptional or satisfy a height bound with given functions.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:138

import Mathlib
import Definitions.hex_9f.hex_4d.Def_BombieriLangHeights_AbcStatement_Pair_truncCount
import Definitions.hex_47.hex_c3.Def_BombieriLangHeights_Arithmetic_ExplicitHeights_FormsBounded
import Definitions.hex_27.hex_32.Def_BombieriLangHeights_Arithmetic_VojtaInequality_EffectiveForm_Specialises

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights
noncomputable section
namespace Arithmetic.ExplicitHeights
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.VojtaInequality Arithmetic.VojtaInequality.EffectiveForm

def LangBound (Q : ℕ → ∀ (P : Pair) (_ : ℕ), (Fin (P.n + 1) → P.K) → Prop) (A : ℕ → ℕ) (e : ℕ → ℕ → ℕ)
    (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K), FormsBounded g P T m 0 f →
    Q g P m f → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises P.x y →
      Common.Arithmetic.VojtaInequality.EffectiveForm.Exceptional (e g (finrank ℚ F)) (y ∘ T) ∨
        logHeight y / finrank ℚ F ≤ A g * P.truncCount y + err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)


