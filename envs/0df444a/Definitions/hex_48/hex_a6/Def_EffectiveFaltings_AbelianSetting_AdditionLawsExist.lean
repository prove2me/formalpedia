-- Prove2me | Definitions.hex_48.hex_a6.Def_EffectiveFaltings_AbelianSetting_AdditionLawsExist
-- name    : EffectiveFaltings_AbelianSetting_AdditionLawsExist
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:53:53.616227+00:00
-- url     : https://prove2.me/theorems/48a68b94-1f9a-5a3d-8d39-c5109767ae7d
-- title:
--   Addition laws exist for closed sets
-- statement:
--   A statement that for any abelian variety over a number field, chart system and closed set $X$, there are homogeneous polynomials cutting out $X$ and polynomial addition laws valid on it.
-- source:
--   alpo.ge/statements_only, EffectiveFaltings.lean:107

import Mathlib
import Definitions.hex_26.hex_d8.Def_Common_Corollaries_LogCotangent_Homogeneous
import Definitions.hex_70.hex_50.Def_EffectiveFaltings_AbelianSetting_AbelianVariety_Charts_IsLawOn

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveFaltings
namespace AbelianSetting
open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial

def AdditionLawsExist : Prop :=
  ∀ (F : Common.AbelianSetting.Ground) [NumberField F] (A : AbelianVariety F) (r : ℕ) (c : A.Charts (r + 1)) (X : Set A.X.left),
    IsClosed X → ∃ (m n : ℕ) (σ : Fin m → MvPolynomial (Fin (r + 1)) F)
      (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F), Common.Corollaries.LogCotangent.Homogeneous σ ∧
      (∀ y : Fin (r + 1) → Common.AbelianSetting.Algebraic, y ≠ 0 →
        ((∀ i, aeval y (σ i) = 0) ↔ ∃ P, c.Coordinates P y ∧ Set.range P.left ⊆ X)) ∧ c.IsLawOn X law


