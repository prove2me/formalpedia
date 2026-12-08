-- Prove2me | Definitions.hex_3f.hex_50.Def_EffectiveFaltingsCosets_AbelianSetting_AbelianVariety_Charts_IsLawOn
-- name    : EffectiveFaltingsCosets_AbelianSetting_AbelianVariety_Charts_IsLawOn
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:51:06.898198+00:00
-- url     : https://prove2.me/theorems/3f505a54-c96a-5ffe-80ca-4824dc7afc99
-- title:
--   Polynomial group law on a chart set
-- statement:
--   A predicate saying a family of polynomial maps computes the point $P Q^{-1}$ in chart coordinates for all points $P$, $Q$ lying in a given set, with some component nonzero.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:293

import Mathlib
import Definitions.hex_27.hex_14.Def_EffectiveFaltingsCosets_AbelianSetting_AbelianVariety_Charts_Coordinates

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveFaltingsCosets
namespace AbelianSetting
open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial

def AbelianVariety.Charts.IsLawOn {F : Common.AbelianSetting.Ground} {A : AbelianVariety F} {r n : ℕ} (c : A.Charts (r + 1)) (X : Set A.X.left)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F) : Prop :=
  ∀ (P Q : A.Point (algebraMap F Common.AbelianSetting.Algebraic)) x y, Set.range P.left ⊆ X → Set.range Q.left ⊆ X → c.Coordinates P x →
    c.Coordinates Q y → (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
      ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → c.Coordinates (P * Q⁻¹) fun l => aeval (Sum.elim x y) (law j l)


