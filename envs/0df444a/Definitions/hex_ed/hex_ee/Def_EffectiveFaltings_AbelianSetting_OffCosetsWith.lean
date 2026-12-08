-- Prove2me | Definitions.hex_ed.hex_ee.Def_EffectiveFaltings_AbelianSetting_OffCosetsWith
-- name    : EffectiveFaltings_AbelianSetting_OffCosetsWith
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:54:18.30355+00:00
-- url     : https://prove2.me/theorems/edee30ab-e988-5b49-8d62-f18d1a3f88ee
-- title:
--   Effective Faltings bound with explicit functions
-- statement:
--   A predicate, parametrized by bound functions $a$ and $B$, stating an effective version of Faltings' theorem for subsets of abelian varieties cut out by bounded-degree polynomials and addition laws over number fields.
-- source:
--   alpo.ge/statements_only, EffectiveFaltings.lean:95

import Mathlib
import Definitions.hex_26.hex_d8.Def_Common_Corollaries_LogCotangent_Homogeneous
import Definitions.hex_6d.hex_53.Def_Common_Corollaries_LogCotangent_coeffHeight
import Definitions.hex_70.hex_50.Def_EffectiveFaltings_AbelianSetting_AbelianVariety_Charts_IsLawOn

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveFaltings
namespace AbelianSetting
open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial

def OffCosetsWith (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Common.AbelianSetting.Ground) [NumberField F] (A : AbelianVariety F) (r : ℕ) (c : A.Charts (r + 1)) (X : Set A.X.left)
    (m n : ℕ) (σ : Fin m → MvPolynomial (Fin (r + 1)) F)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F), Common.Corollaries.LogCotangent.Homogeneous σ →
    (∀ y : Fin (r + 1) → Common.AbelianSetting.Algebraic, y ≠ 0 →
      ((∀ i, aeval y (σ i) = 0) ↔ ∃ P, c.Coordinates P y ∧ Set.range P.left ⊆ X)) → c.IsLawOn X law →
    m + n + r ≤ g → (∀ i, (σ i).totalDegree ≤ g) → (∀ j l, (law j l).totalDegree ≤ g) →
    ∀ (P : A.Point (algebraMap F Common.AbelianSetting.Algebraic)) (z : Fin (r + 1) → F), c.Coordinates P (fun l => z l) → Set.range P.left ⊆ X →
      (∃ H : Subgroup (A.Point (algebraMap F Common.AbelianSetting.Algebraic)), Infinite H ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ X) ∨
        logHeight z ≤ a g * (∑ i, Common.Corollaries.LogCotangent.coeffHeight (σ i) + ∑ j, ∑ l, Common.Corollaries.LogCotangent.coeffHeight (law j l)) +
          B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)


