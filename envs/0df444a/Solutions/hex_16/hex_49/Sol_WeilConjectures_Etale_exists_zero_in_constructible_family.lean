-- Prove2me | solution 1 for WeilConjectures.Etale.exists_zero_in_constructible_family
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T02:58:28.687695+00:00
-- url     : https://prove2.me/submissions/a246ba94-8720-4301-978e-81ebbc5faee1

import Mathlib
import Definitions.hex_36.hex_e0.Def_WeilConjectures_Etale_RSStrict_ConstructibleNeighbourhoodRefinementDefs
import Definitions.hex_e7.hex_d1.Def_WeilConjectures_Etale_HenselNoethStrictHeavy
import Theorems.hex_33.hex_c5.Thm_WeilConjectures_Etale_RSStrict_exists_rational_lift_etale
import Theorems.hex_0d.hex_e5.Thm_WeilConjectures_Etale_RSStrict_genMap_factor_under_refinement
import Theorems.hex_e3.hex_05.Thm_WeilConjectures_Etale_exists_eq_zero_of_filtered_constructible_images
import Theorems.hex_23.hex_5c.Thm_WeilConjectures_Etale_relStep_stalk_eq_zero_strictHenselization

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_zero_in_constructible_family`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FundSucc
open WeilConjectures.P1Proper.ElemFib
open WeilConjectures.PoincareDuality.AcycLocal (piA1 nbhd_w)

namespace WeilConjectures.Etale

open RSStrict

private theorem mapZero_of_neighbourhood_refinement (ℓ : ℕ) [Fact ℓ.Prime]
    {Y X U V : Scheme.{0}} (J : X ⟶ Y) [Etale J]
    (j : U ⟶ X) [Etale j] (j' : V ⟶ X) [Etale j']
    (r : V ⟶ U) (hr : r ≫ j = j') (ν : ℕ)
    {C : Type*} [Category* C] [HasZeroMorphisms C] (F : SmallEtaleAbelianSheaf Y ⥤ C)
    (h : F.map (shriekGenMap ℓ J j ν) = 0) : F.map (shriekGenMap ℓ J j' ν) = 0 := by
  obtain ⟨g, hg⟩ := genMap_factor_under_refinement ℓ J j j' r hr ν
  rw [← hg, CategoryTheory.Functor.map_comp, h, comp_zero]

private theorem exists_stalkZero_in_family (ℓ : ℕ) [Fact ℓ.Prime]
    {K : Type} [Field K] [IsAlgClosed K] {B : Type} [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] (hℓ : IsUnit (ℓ : B)) (D : ElemFibData B) {W : Scheme.{0}}
    (e : W ⟶ D.X) [IsOpenImmersion e] [IsAffine W]
    (u : W ⟶ Spec (.of (Polynomial B))) [Etale u] (hu : e ≫ D.f = u ≫ piA1 B)
    {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W) [Etale j₀] [IsAffine W₀]
    (w₀ : W₀) (hw₀ : IsClosed ({w₀} : Set W₀)) (s : Spec (.of K) ⟶ Spec (.of B))
    (hws : (j₀ ≫ e ≫ D.f) w₀ = s default) (ν : ℕ)
    (a : Spec (.of K) ⟶ bcW₀ D e j₀ (algebraMap B (OSh s)))
    (huq : ∀ y : bcW₀ D e j₀ (algebraMap B (OSh s)),
      pullback.fst j₀ _ y = w₀ → y = a default)
    (N : I₀ a → ANbhd a) (hcof : ∀ V : Nbhd a, ∃ i, Nonempty ((N i).1 ⟶ V))
    (q : ℕ) (hq : q ≠ 2) (x : Spec (OSh s)) :
    ∃ i : I₀ a, (sf (Scheme.pointSmallEtale (geomPt (Spec (OSh s)) x))).map
      ((bcHigher D e (algebraMap B (OSh s)) q).map
        (shriekGenMap ℓ (bcJ₀ D e j₀ (algebraMap B (OSh s))) (N i).1.1.hom ν)) = 0 := by
  obtain ⟨V, j, _, y, _, hy, h⟩ :=
    relStep_stalk_eq_zero_strictHenselization ℓ K hℓ D e u hu j₀ w₀ hw₀ s hws ν x
  obtain ⟨b, hb, _⟩ := exists_rational_lift_etale a j y (huq _ hy)
  obtain ⟨i, ⟨r⟩⟩ := hcof (affineNbhdOf a j b hb).1
  refine ⟨i, ?_⟩
  exact mapZero_of_neighbourhood_refinement ℓ (bcJ₀ D e j₀ (algebraMap B (OSh s)))
    j (N i).1.1.hom r.1.left (nbhd_w a r).symm ν
    (bcHigher D e (algebraMap B (OSh s)) q ⋙ sf (Scheme.pointSmallEtale (geomPt (Spec (OSh s)) x)))
    (h q hq)

/-- Vanishing at one member of a cofinal family of étale neighbourhoods -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime]
    {K : Type} [Field K] [IsAlgClosed K] {B : Type} [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] [IsNoetherianRing B]
    (hℓ : IsUnit (ℓ : B)) (D : ElemFibData B) {W : Scheme.{0}}
    (e : W ⟶ D.X) [IsOpenImmersion e] [IsAffine W]
    (u : W ⟶ Spec (.of (Polynomial B))) [Etale u] (hu : e ≫ D.f = u ≫ piA1 B)
    {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W) [Etale j₀] [IsAffine W₀]
    (w₀ : W₀) (hw₀ : IsClosed ({w₀} : Set W₀)) (s : Spec (.of K) ⟶ Spec (.of B))
    (hws : (j₀ ≫ e ≫ D.f) w₀ = s default) (ν : ℕ)
    (a : Spec (.of K) ⟶ bcW₀ D e j₀ (algebraMap B (OSh s)))
    (huq : ∀ y : bcW₀ D e j₀ (algebraMap B (OSh s)),
      pullback.fst j₀ _ y = w₀ → y = a default)
    (N : I₀ a → ANbhd a) (hcof : ∀ V : Nbhd a, ∃ i, Nonempty ((N i).1 ⟶ V))
    (q : ℕ) (hq : q ≠ 2)
    (hCS : let φ := algebraMap B (OSh s)
      ∀ i, IsConstructibleTorsion ((bcHigher D e φ q).obj
        (shriekGen ℓ ((N i).1.1.hom ≫ bcJ₀ D e j₀ φ) ν)) ∧
      IsConstructibleTorsion ((bcHigher D e φ q).obj
        (shriekGen ℓ (bcJ₀ D e j₀ φ) ν))) :
    let φ := algebraMap B (OSh s)
    ∃ i : I₀ a, (bcHigher D e φ q).map (shriekGenMap ℓ (bcJ₀ D e j₀ φ) (N i).1.1.hom ν) = 0 := by
  let φ := algebraMap B (OSh s)
  let J := bcJ₀ D e j₀ φ
  let F := bcHigher D e φ q
  let obj (i : I₀ a) := (N i).1
  let jn (i : I₀ a) := (obj i).1.hom
  let m (i : I₀ a) := F.map (shriekGenMap ℓ J (jn i) ν)
  let source (i : I₀ a) := F.obj (shriekGen ℓ (jn i ≫ J) ν)
  have hI : Nonempty (I₀ a) := IsCofiltered.nonempty (C := I₀ a)
  have hfac {i j : I₀ a} (r : obj j ⟶ obj i) :
      ∃ g : source j ⟶ source i, g ≫ m i = m j := by
    obtain ⟨g, hg⟩ := genMap_factor_under_refinement ℓ J (jn i) (jn j) r.1.left
      (nbhd_w a r).symm ν
    exact ⟨F.map g, by rw [← CategoryTheory.Functor.map_comp, hg]⟩
  refine exists_eq_zero_of_filtered_constructible_images (S := Spec (OSh s))
    (hCS hI.some).2 source (fun i => (hCS i).1) m ?_ ?_
  · intro i j
    obtain ⟨V, ri, rj, _⟩ := IsCofilteredOrEmpty.cone_objs (obj i) (obj j)
    obtain ⟨k, ⟨r⟩⟩ := hcof V
    exact ⟨k, hfac (i := i) (j := k) (r ≫ ri), hfac (i := j) (j := k) (r ≫ rj)⟩
  · intro x
    dsimp only [m, F, J, φ, jn, obj]
    exact exists_stalkZero_in_family ℓ hℓ D e u hu j₀ w₀ hw₀ s hws ν a huq N hcof q hq x

end WeilConjectures.Etale
end

end
