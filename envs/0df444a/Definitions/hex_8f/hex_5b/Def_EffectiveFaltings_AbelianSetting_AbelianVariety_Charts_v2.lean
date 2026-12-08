-- Prove2me | Definitions.hex_8f.hex_5b.Def_EffectiveFaltings_AbelianSetting_AbelianVariety_Charts_v2
-- name    : EffectiveFaltings_AbelianSetting_AbelianVariety_Charts_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:56.361485+00:00
-- url     : https://prove2.me/theorems/8f5b92c4-0394-5554-856c-faf05c2d0251
-- title:
--   Coordinate charts on an abelian variety
-- statement:
--   A family of $m$ affine open charts covering the variety, with transition ratios satisfying cocycle conditions and generating all functions by polynomials.
-- source:
--   alpo.ge/statements_only, EffectiveFaltings.lean:38

import Mathlib
import Definitions.hex_4d.hex_3c.Def_Common_AbelianSetting_value
import Definitions.hex_91.hex_4d.Def_EffectiveFaltings_AbelianSetting_AbelianVariety_Point_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveFaltings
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


