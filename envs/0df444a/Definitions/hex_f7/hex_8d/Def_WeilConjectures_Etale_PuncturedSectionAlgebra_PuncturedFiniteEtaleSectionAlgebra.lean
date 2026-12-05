-- Prove2me | Definitions.hex_f7.hex_8d.Def_WeilConjectures_Etale_PuncturedSectionAlgebra_PuncturedFiniteEtaleSectionAlgebra
-- name    : WeilConjectures_Etale_PuncturedSectionAlgebra_PuncturedFiniteEtaleSectionAlgebra
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T15:13:44.273932+00:00
-- url     : https://prove2.me/theorems/f78dff17-3cdc-5ee6-b4e1-30fbd75928dd
-- title:
--   The algebra of global sections of a scheme over an affine base
-- statement:
--   Let $R$ be a commutative ring and $f:V\to\operatorname{Spec}R$ a morphism of schemes.
--
--   - `sectionRingMap f`: the ring map $R\to\Gamma(V,\mathcal O_V)$;
--   - `sectionCoverMap f`: the induced morphism $\operatorname{Spec}\Gamma(V,\mathcal O_V)\to\operatorname{Spec}R$;
--   - `sectionBaseChange f g`: for a second morphism $g:W\to\operatorname{Spec}R$, the ring map $\Gamma(V,\mathcal O)\otimes_R\Gamma(W,\mathcal O)\to\Gamma(V\times_{\operatorname{Spec}R}W,\mathcal O)$ (the pushout of commutative rings stands for the tensor product).
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, Proposition 2.3 and its proof (the algebra $B=\Gamma(V',\mathcal O)$ of a finite étale cover of $U$ and its base change to $A[[T]]$), pp. 60–62 (PDF pp. 65–67). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The algebra of global sections of a scheme over an affine base -/

set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale.PuncturedSectionAlgebra

/-- The ring map from `R` to the global sections of a scheme over `Spec R`. -/
def sectionRingMap {R : Type u} [hR : CommRing R] {V : Scheme.{u}}
    (f : V ⟶ Spec (.of R)) : R →+* Γ(V, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appTop).hom

/-- The morphism from the spectrum of the global sections of `V` to `Spec R`. -/
def sectionCoverMap {R : Type u} [hR : CommRing R] {V : Scheme.{u}}
    (f : V ⟶ Spec (.of R)) : Spec Γ(V, ⊤) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (sectionRingMap f))

/-- The map from the tensor product of the global sections of `V` and `W` over `R` to the global sections of their fibre product. -/
def sectionBaseChange {R : Type u} [hR : CommRing R]
    {V W : Scheme.{u}} (f : V ⟶ Spec (.of R)) (g : W ⟶ Spec (.of R)) :
    pushout (CommRingCat.ofHom (sectionRingMap f))
      (CommRingCat.ofHom (sectionRingMap g)) ⟶ Γ(pullback f g, ⊤) :=
  pushout.desc (pullback.fst f g).appTop (pullback.snd f g).appTop (by
    simp only [sectionRingMap, CommRingCat.ofHom_hom, Category.assoc,
      ← Scheme.Hom.comp_appTop, pullback.condition])

end WeilConjectures.Etale.PuncturedSectionAlgebra


