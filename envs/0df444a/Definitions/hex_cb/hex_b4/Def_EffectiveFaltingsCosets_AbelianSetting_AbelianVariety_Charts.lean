-- Prove2me | Definitions.hex_cb.hex_b4.Def_EffectiveFaltingsCosets_AbelianSetting_AbelianVariety_Charts
-- name    : EffectiveFaltingsCosets_AbelianSetting_AbelianVariety_Charts
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:58.762133+00:00
-- url     : https://prove2.me/theorems/cbb4d586-6e7d-58d6-9cb5-d325ef25221a
-- title:
--   Coordinate charts on an abelian variety
-- statement:
--   A family of $m$ affine open charts covering the variety, with transition ratios satisfying cocycle conditions and generating all functions by polynomials.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:38

import Mathlib
import Definitions.hex_4d.hex_3c.Def_Common_AbelianSetting_value
import Definitions.hex_df.hex_34.Def_EffectiveFaltingsCosets_AbelianSetting_AbelianVariety_Point

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveFaltingsCosets
namespace AbelianSetting
open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain IntermediateField Height
    Module Matrix
variable {K : Common.AbelianSetting.Ground} {R S : Type} [CommRing R] [CommRing S] {g h m n : ℕ}
namespace AbelianVariety
variable (A : AbelianVariety K)

structure Charts (m : ℕ) where
  domain : Fin m → A.X.left.Opens
  ratio : ∀ j, Fin m → Γ(A.X.left, domain j)
  affine : ∀ j, IsAffineOpen (domain j)
  cover : ⨆ j, domain j = ⊤
  ratio_self : ∀ j, ratio j j = 1
  inf_eq : ∀ i j, domain j ⊓ domain i = A.X.left.basicOpen (ratio j i)
  ratio_mul : ∀ (R : Type) [CommRing R] (P : Spec (.of R) ⟶ A.X.left) i j k, ⊤ ≤ P ⁻¹ᵁ domain i →
    ⊤ ≤ P ⁻¹ᵁ domain j →
    Common.AbelianSetting.value P _ (ratio j k) = Common.AbelianSetting.value P _ (ratio j i) * Common.AbelianSetting.value P _ (ratio i k)
  generate : ∀ j s, ∃ p : MvPolynomial (Fin m) K,
    ∀ (R : Type) [CommRing R] (e : K →+* R) (P : A.Point e),
    ⊤ ≤ P.left ⁻¹ᵁ domain j → Common.AbelianSetting.value P.left (domain j) s = p.eval₂ e fun i =>
      Common.AbelianSetting.value P.left _ (ratio j i)


