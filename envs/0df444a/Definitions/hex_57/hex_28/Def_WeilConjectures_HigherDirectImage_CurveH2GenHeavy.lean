-- Prove2me | Definitions.hex_57.hex_28.Def_WeilConjectures_HigherDirectImage_CurveH2GenHeavy
-- name    : WeilConjectures_HigherDirectImage_CurveH2GenHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T10:04:56.912673+00:00
-- url     : https://prove2.me/theorems/5728c7f9-d5e1-5159-bd7a-cec6217adeb8
-- title:
--   Restriction of the $\mathbb Z/\ell$-class
-- statement:
--   For $g:Y\to X$ over $R\to L$ ($L$ a field), the restriction of `zClass δ` to $Y$, brought to $\mu_\ell$ by $\varphi_{\rho\zeta}$, is the Kummer boundary of the restriction of $\delta$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 28.1 (tag 03PL), Kummer sequence, p. 31. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e4.hex_17.Def_WeilConjectures_HigherDirectImage_CurveRootsRingHeavy
import Definitions.hex_96.hex_31.Def_WeilConjectures_HigherDirectImage_CurveH2Gen

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Restriction of the $\mathbb Z/\ell$-class -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale WeilConjectures.Etale.GabberAffine

set_option backward.isDefEq.respectTransparency.types false

variable {R : Type} [CommRing R] {X : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of R))
  (ℓ : ℕ) [NeZero ℓ] {ζ : R} (hζ : ζ ^ ℓ = 1)
  (hζu : ∀ k : ℕ, 0 < k → k < ℓ → IsUnit (ζ ^ k - 1)) (hX : IsUnit (ℓ : Γ(X, ⊤)))

variable {Y : Scheme.{0}} (g : Y ⟶ X) {L : Type} [Field L] (c' : Y ⟶ Spec (.of L))
  (ρ : R →+* L) (hgc : g ≫ s = c' ≫ Spec.map (CommRingCat.ofHom ρ))
  (hζ' : IsPrimitiveRoot (ρ ζ) ℓ) (hY : IsUnit (ℓ : Γ(Y, ⊤)))

include hgc in
lemma flat_betaMu_eq :
    (smallEtalePullback g).map (constIsoMuR s ℓ hζ hζu).inv ≫
        (constIso g (ZN.{0} ℓ)).hom ≫ phi c' ℓ hζ' = flat g (betaMu g ℓ) := by
  have h := flat_naturality g (phiR s ℓ hζ) (phi c' ℓ hζ') (betaConst g (ZN.{0} ℓ)) (betaMu g ℓ)
    (phiR_betaMu s ℓ hζ g c' ρ hgc hζ')
  have hc : flat g (betaConst g (ZN.{0} ℓ)) = (constIso g (ZN.{0} ℓ)).hom :=
    ((adjG g).homEquiv _ _).symm_apply_apply _
  rw [hc] at h
  rw [← h, ← Category.assoc, ← Functor.map_comp, ← constIsoMuR_hom s ℓ hζ hζu, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

include hgc in

theorem res_zClass (δ : Ext (freeSheaf (smallEtaleSiteTopology X) (topEtale X)) (Gm X) 1) :
    (res g _ 2 (zClass s ℓ hζ hζu hX δ)).comp
        (Ext.mk₀ ((constIso g (ZN.{0} ℓ)).hom ≫ phi c' ℓ hζ')) (add_zero 2) =
      ((res g (Gm X) 1 δ).comp (Ext.mk₀ (flat g (betaGm g))) (add_zero 1)).comp
        (Kummer.shortExact (X := Y) ℓ hY).extClass rfl := by
  rw [zClass, Gabber.res_comp_mk₀, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    flat_betaMu_eq s ℓ hζ hζu g c' ρ hgc hζ']
  exact res_kummer g ℓ hX hY δ

end WeilConjectures.HigherDirectImage.Curve


