-- Prove2me | Definitions.hex_2e.hex_30.Def_WeilConjectures_Etale_OpenRestrictionExt
-- name    : WeilConjectures_Etale_OpenRestrictionExt
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T06:57:20.250343+00:00
-- url     : https://prove2.me/theorems/2e300d9d-d8b5-541a-9df4-1f4fd58bb6eb
-- title:
--   Restriction of Ext classes along open subschemes
-- statement:
--   For a scheme $X$ and an abelian sheaf $G$ on $X_{ét}$:
--   - Sections and $\operatorname{Ext}$ classes over an empty étale object vanish (the free sheaf on it is zero).
--   - `resO h ξ`: restriction of $\xi\in\operatorname{Ext}^n(\mathbb Z[O'],G)$ to an open $O\le O'$; restrictions compose (`resO_resO`).
--   - The inclusions of opens are monomorphisms of étale objects (instance `mono_oHom`); $O\cap O'$ is their pullback, and two opens covering $O''$ form a covering sieve of $O''$.
--   - `bO S a`: the basic open $D(a)$ of $\operatorname{Spec}S$.
-- source:
--   Auxiliary lemmas of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4c.hex_60.Def_WeilConjectures_Etale_MayerVietoris
import Definitions.hex_c0.hex_2e.Def_WeilConjectures_Etale_OpenEtaleObjects

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Restriction of Ext classes along open subschemes -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry

namespace WeilConjectures.Etale.B7

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

section General

variable {X : Scheme.{u}}

lemma subsingleton_sections_of_isEmpty (G : FiniteFields.Etale.SmallEtaleAbelianSheaf X)
    (W : X.Etale) [IsEmpty W.left] : Subsingleton (ToType (G.obj.obj (op W))) := by
  refine ⟨fun σ₁ σ₂ ↦ isSeparated_ofArrows G (P := fun e : PEmpty.{u + 1} ↦ W)
    (fun e ↦ e.elim) ?_ (fun e ↦ e.elim)⟩
  ext x
  exact (IsEmpty.false x).elim

lemma isZero_freeSheaf_of_isEmpty (W : X.Etale) [IsEmpty W.left] :
    IsZero (freeSheaf (Scheme.smallEtaleTopology X) W) := by
  rw [IsZero.iff_id_eq_zero]
  have := subsingleton_sections_of_isEmpty (freeSheaf (Scheme.smallEtaleTopology X) W) W
  exact (homFreeSheafEquiv _ W _).injective (Subsingleton.elim _ _)

lemma ext_eq_zero_of_isEmpty (W : X.Etale) [IsEmpty W.left] {G : FiniteFields.Etale.SmallEtaleAbelianSheaf X}
    {n : ℕ} (ξ : Ext (freeSheaf (Scheme.smallEtaleTopology X) W) G n) : ξ = 0 := by
  rw [← Ext.mk₀_id_comp ξ, (isZero_freeSheaf_of_isEmpty W).eq_of_src (𝟙 _) 0, Ext.mk₀_zero,
    Ext.zero_comp]

/-- Restriction of an Ext class from the open `O'` to a smaller open `O`. -/
abbrev resO {O O' : X.Opens} (h : O ≤ O') {G : FiniteFields.Etale.SmallEtaleAbelianSheaf X} {n : ℕ}
    (ξ : Ext (freeSheaf (Scheme.smallEtaleTopology X) (oE O')) G n) :
    Ext (freeSheaf (Scheme.smallEtaleTopology X) (oE O)) G n :=
  (Ext.mk₀ ((freeSheafFunctor _).map (oHom h))).comp ξ (zero_add n)

lemma resO_resO {O O' O'' : X.Opens} (h : O ≤ O') (h' : O' ≤ O'')
    {G : FiniteFields.Etale.SmallEtaleAbelianSheaf X} {n : ℕ}
    (ξ : Ext (freeSheaf (Scheme.smallEtaleTopology X) (oE O'')) G n) :
    resO h (resO h' ξ) = resO (h.trans h') ξ := by
  rw [resO, resO, ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, ← Functor.map_comp,
    oE_hom_ext (oHom h ≫ oHom h') (oHom (h.trans h'))]

lemma resO_eq_self_of_eq {O O' : X.Opens} (e : O = O') (h : O' ≤ O)
    {G : FiniteFields.Etale.SmallEtaleAbelianSheaf X} {n : ℕ}
    (ξ : Ext (freeSheaf (Scheme.smallEtaleTopology X) (oE O)) G n)
    (hξ : resO h ξ = 0) : ξ = 0 := by
  have h2 : resO e.le (resO h ξ) = ξ := by
    rw [resO_resO]
    unfold resO
    rw [oE_hom_ext (oHom (e.le.trans h)) (𝟙 _), CategoryTheory.Functor.map_id, Ext.mk₀_id_comp]
  rw [← h2, hξ, resO, Ext.comp_zero]

/-- Inclusions of opens are monomorphisms of étale objects. Registered as an instance. -/
instance mono_oHom {O O' : X.Opens} (h : O ≤ O') : Mono (oHom h) :=
  ⟨fun a b _ ↦ oE_hom_ext a b⟩

lemma isPullback_oHom {O O' O'' : X.Opens} (h : O ≤ O'') (h' : O' ≤ O'') :
    IsPullback (oHom (inf_le_left : O ⊓ O' ≤ O)) (oHom (inf_le_right : O ⊓ O' ≤ O'))
      (oHom h) (oHom h') := by
  refine ⟨⟨oE_hom_ext _ _⟩, ⟨PullbackCone.IsLimit.mk _ (fun c ↦ ?_) (fun c ↦ oE_hom_ext _ _)
    (fun c ↦ oE_hom_ext _ _) (fun c _ _ _ ↦ oE_hom_ext _ _)⟩⟩
  · have hle : Set.range c.pt.hom ⊆ Set.range (O ⊓ O').ι := by
      rintro _ ⟨y, rfl⟩
      have hw1 : c.fst.left ≫ O.ι = c.pt.hom := MorphismProperty.Over.w c.fst
      have hw2 : c.snd.left ≫ O'.ι = c.pt.hom := MorphismProperty.Over.w c.snd
      have h1 : (c.fst.left ≫ O.ι) y = c.pt.hom y := congrArg (fun φ ↦ φ y) hw1
      have h2 : (c.snd.left ≫ O'.ι) y = c.pt.hom y := congrArg (fun φ ↦ φ y) hw2
      rw [Scheme.Hom.comp_apply] at h1 h2
      refine ⟨⟨c.pt.hom y, ?_, ?_⟩, rfl⟩
      · rw [← h1]; exact (c.fst.left y).2
      · rw [← h2]; exact (c.snd.left y).2
    exact MorphismProperty.Over.homMk (IsOpenImmersion.lift (O ⊓ O').ι c.pt.hom hle)
      (IsOpenImmersion.lift_fac _ _ _) trivial

lemma ofTwoArrows_oHom_mem {O O' O'' : X.Opens} (h : O ≤ O'') (h' : O' ≤ O'')
    (hcov : O'' ≤ O ⊔ O') :
    Sieve.ofTwoArrows (oHom h) (oHom h') ∈ Scheme.smallEtaleTopology X (oE O'') := by
  rw [Sieve.ofTwoArrows, Scheme.ofArrows_mem_smallEtaleTopology_iff]
  refine Set.eq_univ_of_forall fun x ↦ ?_
  let x' : O'' := x
  have hx : x'.1 ∈ O ⊔ O' := hcov x'.2
  rcases hx with hx | hx
  · refine Set.mem_iUnion.2 ⟨WalkingPair.left, ⟨⟨x'.1, hx⟩, ?_⟩⟩
    apply (O''.ι.isOpenEmbedding).injective
    change (X.homOfLE h ≫ O''.ι) ⟨x'.1, hx⟩ = _
    rw [Scheme.homOfLE_ι]
    rfl
  · refine Set.mem_iUnion.2 ⟨WalkingPair.right, ⟨⟨x'.1, hx⟩, ?_⟩⟩
    apply (O''.ι.isOpenEmbedding).injective
    change (X.homOfLE h' ≫ O''.ι) ⟨x'.1, hx⟩ = _
    rw [Scheme.homOfLE_ι]
    rfl

end General

section ZGY0

variable {S : Type u} [CommRing S]


variable (S) in

/-- The basic open `D(a)` of `Spec S`. -/
abbrev bO (a : S) : (Torsor.SpecR S).Opens := PrimeSpectrum.basicOpen a

end ZGY0

end WeilConjectures.Etale.B7


