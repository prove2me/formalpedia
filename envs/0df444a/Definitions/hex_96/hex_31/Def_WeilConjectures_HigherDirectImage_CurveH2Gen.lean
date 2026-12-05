-- Prove2me | Definitions.hex_96.hex_31.Def_WeilConjectures_HigherDirectImage_CurveH2Gen
-- name    : WeilConjectures_HigherDirectImage_CurveH2Gen
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:54:56.615638+00:00
-- url     : https://prove2.me/theorems/9631ae8c-ee1b-5038-bd6b-5f7642812c69
-- title:
--   A $\mathbb Z/\ell$-class from a class of $H^1(\mathbb G_m)$
-- statement:
--   For $s:X\to\operatorname{Spec}R$, $\zeta\in R$ an $\ell$-th root of unity primitive at every point and $\ell$ invertible on $X$, `zClass δ` $=\varphi_\zeta^{-1}(\partial_{\mathrm{Kummer}}\delta)\in H^2(X,\mathbb Z/\ell)$ for $\delta\in H^1(X,\mathbb G_m)$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 28.1 (tag 03PL), Kummer sequence, p. 31. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a2.hex_2c.Def_WeilConjectures_HigherDirectImage_CurveKummerRes
import Definitions.hex_6b.hex_bc.Def_WeilConjectures_HigherDirectImage_CurveRootsRing

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A $\mathbb Z/\ell$-class from a class of $H^1(\mathbb G_m)$ -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale WeilConjectures.Etale.GabberAffine

set_option backward.isDefEq.respectTransparency.types false

variable {R : Type} [CommRing R] {X : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of R))
  (ℓ : ℕ) [NeZero ℓ] {ζ : R} (hζ : ζ ^ ℓ = 1)
  (hζu : ∀ k : ℕ, 0 < k → k < ℓ → IsUnit (ζ ^ k - 1)) (hX : IsUnit (ℓ : Γ(X, ⊤)))

/-- The class `φ_ζ⁻¹ ∂ δ ∈ H²(X, ℤ/ℓ)` of `δ ∈ H¹(X, 𝔾_m)`. -/
def zClass (δ : Ext (freeSheaf (smallEtaleSiteTopology X) (topEtale X)) (Gm X) 1) :
    Ext (freeSheaf (smallEtaleSiteTopology X) (topEtale X)) (constZN X ℓ) 2 :=
  (δ.comp (Kummer.shortExact (X := X) ℓ hX).extClass rfl).comp
    (Ext.mk₀ (constIsoMuR s ℓ hζ hζu).inv) (add_zero 2)

variable {Y : Scheme.{0}} (g : Y ⟶ X) {L : Type} [Field L] (c' : Y ⟶ Spec (.of L))
  (ρ : R →+* L) (hgc : g ≫ s = c' ≫ Spec.map (CommRingCat.ofHom ρ))
  (hζ' : IsPrimitiveRoot (ρ ζ) ℓ) (hY : IsUnit (ℓ : Γ(Y, ⊤)))

end WeilConjectures.HigherDirectImage.Curve


