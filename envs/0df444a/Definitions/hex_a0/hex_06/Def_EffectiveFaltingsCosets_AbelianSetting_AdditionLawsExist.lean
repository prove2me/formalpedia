-- Prove2me | Definitions.hex_a0.hex_06.Def_EffectiveFaltingsCosets_AbelianSetting_AdditionLawsExist
-- name    : EffectiveFaltingsCosets_AbelianSetting_AdditionLawsExist
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:53:13.570578+00:00
-- url     : https://prove2.me/theorems/a0060ec8-f968-512e-9e9c-7bbe9af7f827
-- title:
--   Addition laws exist for closed sets
-- statement:
--   A statement that for any abelian variety over a number field, chart system and closed set $X$, there are homogeneous polynomials cutting out $X$ and polynomial addition laws valid on it.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:311

import Mathlib
import Definitions.hex_26.hex_d8.Def_Common_Corollaries_LogCotangent_Homogeneous
import Definitions.hex_3f.hex_50.Def_EffectiveFaltingsCosets_AbelianSetting_AbelianVariety_Charts_IsLawOn

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveFaltingsCosets
namespace AbelianSetting
open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial

def AdditionLawsExist : Prop :=
  ∀ (F : Common.AbelianSetting.Ground) [NumberField F] (A : AbelianVariety F) (r : ℕ) (c : A.Charts (r + 1)) (X : Set A.X.left),
    IsClosed X → ∃ (m n : ℕ) (σ : Fin m → MvPolynomial (Fin (r + 1)) F)
      (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F), Common.Corollaries.LogCotangent.Homogeneous σ ∧
      (∀ y : Fin (r + 1) → Common.AbelianSetting.Algebraic, y ≠ 0 →
        ((∀ i, aeval y (σ i) = 0) ↔ ∃ P, c.Coordinates P y ∧ Set.range P.left ⊆ X)) ∧ c.IsLawOn X law


