-- Prove2me | Definitions.hex_86.hex_ad.Def_WeilConjectures_Etale_StalkBaseChangeSec
-- name    : WeilConjectures_Etale_StalkBaseChangeSec
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:13:25.647151+00:00
-- url     : https://prove2.me/theorems/86adf555-d693-5f94-872d-1481eb8f6ba2
-- title:
--   Sections over the strict henselization fibres and the base change square
-- statement:
--   Let $Y'=Y\times_XX'$ be a cartesian square with $f:Y\to X$, $g:X'\to X$, $f':Y'\to X'$, $g':Y'\to Y$, $f$ and $f'$ quasi-compact and quasi-separated, and $s'$ a geometric point of $X'$ with separably closed field. The projection of the limit cone of $Y\times_S\operatorname{Spec}\mathcal O^{sh}_s$ is compatible with the sections `gamma`; `bfp f' s' b` is the map of base-changed neighbourhoods induced by a map $b$ from a neighbourhood of $s'$ to the base change of a neighbourhood of $gs'$; equality of Ext composites is invariant under rewriting the two morphisms.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_3d.hex_45.Def_WeilConjectures_Etale_StalkBaseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Sections over the strict henselization fibres and the base change square -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.ShStalk

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe w u

open ProLim CohPb

lemma gammaY_left_fst {S Y : Scheme.{u}} (f : Y ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S) (j : I₀ s) :
    (gamma (c := cY s f) (psh s f) (hpY s f) j).left ≫
        pullback.fst ((smallEtaleBaseChange f).obj ((D₀ s).obj j)).hom (psh s f) =
      (cY s f).π.app j :=
  gamma_left_fst' _ _ j

lemma gammaY_left_fst_assoc {S Y : Scheme.{u}} (f : Y ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S) (j : I₀ s) {Z : Scheme.{u}}
    (e : ((smallEtaleBaseChange f).obj ((D₀ s).obj j)).left ⟶ Z) :
    (gamma (c := cY s f) (psh s f) (hpY s f) j).left ≫
        pullback.fst ((smallEtaleBaseChange f).obj ((D₀ s).obj j)).hom (psh s f) ≫ e =
      (cY s f).π.app j ≫ e := by
  rw [← Category.assoc, gammaY_left_fst]

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f']
  [QuasiSeparated f'] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ X')

variable (f') in

/-- The map of base-changed étale neighbourhoods induced by a map of neighbourhoods. -/
abbrev bfp {j : I₀ (s' ≫ g)} {k : I₀ s'}
    (b : (J₀ s').obj k ⟶ (bcN g s').obj ((J₀ (s' ≫ g)).obj j)) :
    (bcSys f' (D₀ s')).obj k ⟶ (smallEtaleBaseChange f').obj
      ((smallEtaleBaseChange g).obj ((D₀ (s' ≫ g)).obj j)) :=
  (smallEtaleBaseChange f').map b.1

variable (f') in
@[reassoc]
lemma bfp_left_fst {j : I₀ (s' ≫ g)} {k : I₀ s'}
    (b : (J₀ s').obj k ⟶ (bcN g s').obj ((J₀ (s' ≫ g)).obj j)) :
    (bfp f' s' b).left ≫
        pullback.fst ((smallEtaleBaseChange g).obj ((D₀ (s' ≫ g)).obj j)).hom f' =
      pullback.fst ((D₀ s').obj k).hom f' ≫ b.1.left :=
  bc_map_fst' f' b.1

@[reassoc]
lemma tY_left_fst' :
    (tY h s').left ≫ pullback.fst (topEt (Ysh (s' ≫ g) f)).hom (phiY h s') = phiY h s' :=
  tY_left_fst h s'

lemma nf_congr {𝒞 : Type*} [Category 𝒞] [Abelian 𝒞] [HasExt.{w} 𝒞] {A B C D : 𝒞} {q : ℕ}
    {σ σ' : A ⟶ B} {θ θ' : C ⟶ D} (z : Ext B C q) (hσ : σ = σ') (hθ : θ = θ') :
    (Ext.mk₀ σ).comp (z.comp (Ext.mk₀ θ) (add_zero q)) (zero_add q) =
      (Ext.mk₀ σ').comp (z.comp (Ext.mk₀ θ') (add_zero q)) (zero_add q) := by
  subst hσ hθ; rfl

end WeilConjectures.Etale.ShStalk


