-- Prove2me | Definitions.hex_70.hex_50.Def_EffectiveFaltings_AbelianSetting_AbelianVariety_Charts_IsLawOn
-- name    : EffectiveFaltings_AbelianSetting_AbelianVariety_Charts_IsLawOn
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:51:34.910497+00:00
-- url     : https://prove2.me/theorems/7050f652-b81e-53ad-8a47-fa571b25042a
-- title:
--   Polynomial group law on a chart set
-- statement:
--   A predicate saying a family of polynomial maps computes the point $P Q^{-1}$ in chart coordinates for all points $P$, $Q$ lying in a given set, with some component nonzero.
-- source:
--   alpo.ge/statements_only, EffectiveFaltings.lean:89

import Mathlib
import Definitions.hex_b0.hex_79.Def_EffectiveFaltings_AbelianSetting_AbelianVariety_Charts_Coordinates_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveFaltings
namespace AbelianSetting
open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial

def AbelianVariety.Charts.IsLawOn {F : Common.AbelianSetting.Ground} {A : AbelianVariety F} {r n : ℕ} (c : A.Charts (r + 1)) (X : Set A.X.left)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F) : Prop :=
  ∀ (P Q : A.Point (algebraMap F Common.AbelianSetting.Algebraic)) x y, Set.range P.left ⊆ X → Set.range Q.left ⊆ X → c.Coordinates P x →
    c.Coordinates Q y → (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
      ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → c.Coordinates (P * Q⁻¹) fun l => aeval (Sum.elim x y) (law j l)


