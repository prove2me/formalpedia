-- Prove2me | Definitions.hex_1c.hex_66.Def_WeilConjectures_TraceFormula_ExactFunctorExtClass
-- name    : WeilConjectures_TraceFormula_ExactFunctorExtClass
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-28T15:48:37.153053+00:00
-- url     : https://prove2.me/theorems/1c6607e6-60f8-5958-b156-a2934857a045
-- title:
--   Ext classes given by cochain maps to injective resolutions, and extension of maps of resolutions from N to Z
-- statement:
--   Let $\mathcal C$ be an abelian category with a derived category $D(\mathcal C)$ and localization functor $Q$.
--   - For a map $\iota:Y[0]\to I$ of cochain complexes with $Q(\iota)$ invertible and a cochain map $u:X[0]\to I[n]$, `eCl ι u` is the class $Q(u)\circ Q(\iota)^{-1}$, a shifted morphism $X[0]\to Y[0][n]$ in $D(\mathcal C)$.
--   - For an additive functor $G:\mathcal C\to\mathcal D$, complexes $K$ (in $\mathcal C$) and $L$ (in $\mathcal D$) indexed by $\mathbb N$, a map $\psi:G(K)\to L$ and an embedding of complex shapes $e$, `extendMapG` is the induced map $G(K^{\mathrm{ext}})\to L^{\mathrm{ext}}$ between the extended complexes (components $\psi$ in the image of $e$, zero elsewhere); `ψZ` is the case of the embedding $\mathbb N\to\mathbb Z$ applied to injective resolutions.
--
--   They serve to compute the image of an Ext class $\mathrm{extMk}_R(c)$ under an exact functor $G$ as $\mathrm{extMk}_{R'}(G(c)\circ\psi)$, for a map $\psi:G(R)\to R'$ of resolutions over the identity.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.CategoryTheory.Abelian.Injective.Ext

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Ext classes given by cochain maps to injective resolutions, and extension of maps of resolutions from N to Z -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian CochainComplex HomComplex DerivedCategory

namespace WeilConjectures.TraceFormula.Proj

universe w w' u u' v v'

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory D]
  (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- The class `Q(u) ∘ Q(ι)⁻¹` in the derived category, for `ι : Y[0] ⟶ I` with `Q(ι)` invertible and `u : X[0] ⟶ I⟦n⟧`. -/
noncomputable def eCl {X Y : C} {I : CochainComplex C ℤ}
    (ι : (CochainComplex.singleFunctor C 0).obj Y ⟶ I)
    [IsIso (Q.map ι)] {n : ℤ} (u : (CochainComplex.singleFunctor C 0).obj X ⟶ I⟦n⟧) :
    ShiftedHom ((DerivedCategory.singleFunctor C 0).obj X)
      ((DerivedCategory.singleFunctor C 0).obj Y) n :=
  (ShiftedHom.mk₀ _ rfl ((singleFunctorIsoCompQ C 0).hom.app X)).comp
    ((ShiftedHom.map u Q).comp (.mk₀ _ rfl (inv (Q.map ι) ≫ (singleFunctorIsoCompQ C 0).inv.app Y))
      (zero_add _)) (add_zero _)

section Extend

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'} (e : c.Embedding c')
  {K : HomologicalComplex C c} {L : HomologicalComplex D c}
  (ψ : (G.mapHomologicalComplex c).obj K ⟶ L)

/-- The components of `extendMapG`: `ψ` on indices in the image of the embedding, zero elsewhere. -/
noncomputable def mapXG : ∀ (i : Option ι), G.obj (HomologicalComplex.extend.X K i) ⟶
    HomologicalComplex.extend.X L i
  | some i => ψ.f i
  | none => 0

omit [HasDerivedCategory C] [HasDerivedCategory D] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G] in
lemma mapXG_some {i : Option ι} {a : ι} (hi : i = some a) :
    mapXG G ψ i = G.map (HomologicalComplex.extend.XIso K hi).hom ≫ ψ.f a ≫
      (HomologicalComplex.extend.XIso L hi).inv := by
  subst hi
  dsimp only [mapXG, HomologicalComplex.extend.XIso]
  erw [eqToIso_refl, Iso.refl_hom, Iso.refl_inv, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.comp_id]

omit [HasDerivedCategory C] [HasDerivedCategory D] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G] in
lemma mapXG_none {i : Option ι} (hi : i = none) : mapXG G ψ i = 0 := by subst hi; rfl

set_option backward.isDefEq.respectTransparency false in

/-- The map `G(K.extend e) ⟶ L.extend e` induced by `ψ : G(K) ⟶ L`. -/
noncomputable def extendMapG :
    (G.mapHomologicalComplex c').obj (K.extend e) ⟶ L.extend e where
  f i' := mapXG G ψ (e.r i')
  comm' i' j' _ := by
    change _ = G.map ((K.extend e).d i' j') ≫ _
    by_cases hi : ∃ i, e.f i = i'
    · obtain ⟨i, hi⟩ := hi
      by_cases hj : ∃ j, e.f j = j'
      · obtain ⟨j, hj⟩ := hj
        rw [K.extend_d_eq e hi hj, L.extend_d_eq e hi hj,
          mapXG_some G ψ (e.r_eq_some hi), mapXG_some G ψ (e.r_eq_some hj)]
        simp only [HomologicalComplex.extendXIso, Functor.map_comp, Category.assoc,
          Iso.inv_hom_id_assoc, Iso.map_inv_hom_id_assoc]
        congr 1
        exact ψ.comm_assoc i j _
      · have hj' := e.r_eq_none j' (fun j'' hj'' => hj ⟨j'', hj''⟩)
        dsimp [HomologicalComplex.extend]
        rw [HomologicalComplex.extend.d_none_eq_zero' _ _ _ hj',
          HomologicalComplex.extend.d_none_eq_zero' _ _ _ hj', mapXG_none G ψ hj']
        simp
    · have hi' := e.r_eq_none i' (fun i'' hi'' => hi ⟨i'', hi''⟩)
      dsimp [HomologicalComplex.extend]
      rw [HomologicalComplex.extend.d_none_eq_zero _ _ _ hi',
        HomologicalComplex.extend.d_none_eq_zero _ _ _ hi', mapXG_none G ψ hi']
      simp

omit [HasDerivedCategory C] [HasDerivedCategory D] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G] in
lemma extendMapG_f {i : ι} {i' : ι'} (h : e.f i = i') :
    (extendMapG G e ψ).f i' = G.map (K.extendXIso e h).hom ≫ ψ.f i ≫ (L.extendXIso e h).inv :=
  mapXG_some G ψ (e.r_eq_some h)

end Extend

section ExtMk

variable {Y : C} (R : InjectiveResolution Y) (R' : InjectiveResolution (G.obj Y))
  (ψ : (G.mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)
  (hψ : G.map (R.ι.f 0) ≫ ψ.f 0 = R'.ι.f 0)

/-- The map `ψ` between injective resolutions, extended from `ℕ` to `ℤ`. -/
noncomputable abbrev ψZ : (G.mapHomologicalComplex _).obj R.cochainComplex ⟶ R'.cochainComplex :=
  extendMapG G ComplexShape.embeddingUpNat ψ

end ExtMk

end WeilConjectures.TraceFormula.Proj


