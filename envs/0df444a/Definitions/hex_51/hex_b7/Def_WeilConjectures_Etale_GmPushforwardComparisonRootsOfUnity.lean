-- Prove2me | Definitions.hex_51.hex_b7.Def_WeilConjectures_Etale_GmPushforwardComparisonRootsOfUnity
-- name    : WeilConjectures_Etale_GmPushforwardComparisonRootsOfUnity
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T04:47:25.448063+00:00
-- url     : https://prove2.me/theorems/51b75bd0-ba37-5075-8c4c-84d3a9d0266f
-- title:
--   The map $\mathbb Z/N\to\mu_N$ given by a primitive root of unity is compatible with pullback
-- statement:
--   Let $g:Y'\to Y$ be a morphism of schemes (universe $0$) over a field map $\rho:K\to K'$, that is $c:Y\to\operatorname{Spec}K$ and $c':Y'\to\operatorname{Spec}K'$ with $g\circ c$ equal to $c'$ followed by $\operatorname{Spec}\rho$ (hypothesis `hgc`).
--   - For étale $U\to Y$, $U'\to Y'$ and $h:U'\to U$ over $g$, pulling back along $h$ sends the image of $a\in K$ in $\Gamma(U,\mathcal O)$ to the image of $\rho(a)$ in $\Gamma(U',\mathcal O)$ (`toGamma_semilinear`).
--   - Let $N\ne0$, $\zeta\in K$ a primitive $N$-th root of unity such that $\rho(\zeta)$ is also primitive. Then $\rho(\zeta^k)=\rho(\zeta)^k$ for $k\in\mathbb Z/N$ (`zetaHom_map`).
--   - The maps $\mathbb Z/N\to\mathbb G_m$, $k\mapsto\zeta^k$, on $Y$ and $k\mapsto\rho(\zeta)^k$ on $Y'$ commute with the comparison maps $\mathbb Z/N_Y\to g_*\mathbb Z/N_{Y'}$ and $\mathbb G_{m,Y}\to g_*\mathbb G_{m,Y'}$ (`phiGm_betaGm`), and likewise with values in $\mu_N$ (`phi_betaMu`).
-- source:
--   Auxiliary compatibility lemmas of this formalization (coherence of the identification $\mathbb Z/N\cong\mu_N$ given by a primitive root of unity with pullback); no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ba.hex_62.Def_WeilConjectures_Etale_DivisorSequence
import Definitions.hex_79.hex_fc.Def_WeilConjectures_Etale_FreeSheafComplement
import Definitions.hex_49.hex_56.Def_WeilConjectures_Etale_GmPushforwardComparisonComplement

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The map $\mathbb Z/N\to\mu_N$ given by a primitive root of unity is compatible with pullback -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {Y Y' : Scheme.{0}} (g : Y' ⟶ Y)

variable {K K' : Type} [Field K] [Field K'] (c : Y ⟶ Spec (.of K)) (c' : Y' ⟶ Spec (.of K'))
  (ρ : K →+* K') (hgc : g ≫ c = c' ≫ Spec.map (CommRingCat.ofHom ρ))

include hgc in

lemma toGamma_semilinear {U : Y.Etale} {U' : Y'.Etale} (h : U'.left ⟶ U.left)
    (hh : h ≫ U.hom = U'.hom ≫ g) (a : K) :
    h.appTop (toGamma c U a) = toGamma c' U' (ρ a) := by
  simp only [toGamma, RingHom.coe_comp, Function.comp_apply]
  have key : ∀ {A B C : Scheme.{0}} (f₁ : A ⟶ B) (f₂ : B ⟶ C) (x : Γ(C, ⊤)),
      f₁.appTop (f₂.appTop x) = (f₁ ≫ f₂).appTop x := fun f₁ f₂ x ↦ by
    rw [Scheme.Hom.comp_appTop]; rfl
  rw [key, ← Category.assoc, hh, Category.assoc, hgc, ← Category.assoc, ← key]
  congr 1
  have := congrArg (fun φ ↦ φ.hom a) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ρ))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at this
  exact this.symm

variable (N : ℕ) [NeZero N] {ζ : K} (hζ : IsPrimitiveRoot ζ N) (hζ' : IsPrimitiveRoot (ρ ζ) N)

omit [NeZero N] in
lemma zetaHom_map [NeZero N] (k : ZMod N) :
    ρ ((Additive.toMul (zetaHom N hζ k) : Kˣ) : K) = ((Additive.toMul (zetaHom N hζ' k) : K'ˣ) : K') := by
  rw [← ZMod.natCast_zmod_val k, zetaHom_natCast, zetaHom_natCast]
  simp [zetaUnit, map_pow]

include hgc in

theorem phiGm_betaGm :
    phiGm c N hζ ≫ betaGm g = betaConst g (ZN N) ≫ (smallEtalePushforward g).map (phiGm c' N hζ') := by
  apply ((constAdj Y).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right]
  rw [← cancel_mono ((smallEtalePushforwardTerminalSectionsIso g).hom.app (Gm Y'))]
  rw [Category.assoc, Category.assoc]
  erw [(smallEtalePushforwardTerminalSectionsIso g).hom.naturality (phiGm c' N hζ')]
  conv_rhs => rw [← Category.assoc]
  erw [betaConst_unit]
  rw [← Adjunction.homEquiv_unit]
  ext k
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply]
  rw [constAdj_homEquiv_apply, constAdj_homEquiv_apply, tsIso_app]
  erw [phiGm_app_toSheafify, phiGm_app_toSheafify]
  apply Gm.unit_injective
  apply Units.ext
  rw [Gm.unit_map]
  erw [Gm.unit_betaGm]
  rw [Gm.unit_psiApp, Gm.unit_psiApp, Units.coe_map, Units.coe_map]
  have hh : ((PreservesTerminal.iso (smallEtaleBaseChange g)).inv.left ≫
      pullback.fst (⊤_ SmallEtaleSite Y).hom g) ≫ (⊤_ SmallEtaleSite Y).hom =
        (⊤_ SmallEtaleSite Y').hom ≫ g := by
    have hc := pullback.condition (f := (⊤_ SmallEtaleSite Y).hom) (g := g)
    rw [Category.assoc]
    erw [hc]
    have hw := MorphismProperty.Over.w (PreservesTerminal.iso (smallEtaleBaseChange g)).inv
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) hw)
  have := toGamma_semilinear g c c' ρ hgc _ hh ((Additive.toMul (zetaHom N hζ k.down) : Kˣ) : K)
  change _ = toGamma c' (⊤_ SmallEtaleSite Y') ((Additive.toMul (zetaHom N hζ' k.down) : K'ˣ) : K')
  rw [← zetaHom_map ρ N hζ hζ', ← this, Scheme.Hom.comp_appTop]
  rfl

include hgc in

theorem phi_betaMu :
    phi c N hζ ≫ betaMu g N = betaConst g (ZN N) ≫ (smallEtalePushforward g).map (phi c' N hζ') := by
  rw [← cancel_mono ((smallEtalePushforward g).map (kernel.ι (N • 𝟙 (Gm Y')))), Category.assoc,
    betaMu_ι, ← Category.assoc, phi_comp_ι, Category.assoc, ← Functor.map_comp, phi_comp_ι]
  exact phiGm_betaGm g c c' ρ hgc N hζ hζ'

end WeilConjectures.Etale


