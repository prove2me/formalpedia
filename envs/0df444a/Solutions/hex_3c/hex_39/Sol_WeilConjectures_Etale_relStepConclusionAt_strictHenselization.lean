-- Prove2me | solution 1 for WeilConjectures.Etale.relStepConclusionAt_strictHenselization
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T12:00:41.695936+00:00
-- url     : https://prove2.me/submissions/3168e7b1-5aa4-4156-8266-e89809153e4a

import Mathlib
import Definitions.hex_36.hex_e0.Def_WeilConjectures_Etale_RSStrict_ConstructibleNeighbourhoodRefinementDefs
import Theorems.hex_71.hex_4d.Thm_WeilConjectures_Etale_RSStrict_constructible_neighbourhood_refinement
import Theorems.hex_33.hex_c5.Thm_WeilConjectures_Etale_RSStrict_exists_rational_lift_etale
import Theorems.hex_52.hex_7a.Thm_WeilConjectures_Etale_RSStrict_exists_rational_neighbourhood_base
import Theorems.hex_19.hex_9c.Thm_WeilConjectures_Etale_RSStrict_exists_small_neighbourhood_mapping
import Theorems.hex_0d.hex_e5.Thm_WeilConjectures_Etale_RSStrict_genMap_factor_under_refinement
import Theorems.hex_16.hex_49.Thm_WeilConjectures_Etale_exists_zero_in_constructible_family
import Theorems.hex_36.hex_39.Thm_WeilConjectures_Etale_relStep_image2_stable_strictHenselization

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relStepConclusionAt_strictHenselization`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FundSucc
open WeilConjectures.P1Proper.ElemFib WeilConjectures.ProjLine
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

private theorem relStepConclusionAt_of_constant_factor (ℓ : ℕ) [Fact ℓ.Prime]
    {B : Type} [CommRing B] (D : ElemFibData B) {W : Scheme.{0}} (e : W ⟶ D.X)
    [IsOpenImmersion e] {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W) [Etale j₀]
    {B' : Type} [CommRing B'] (φ : B →+* B') (ν : ℕ) (w₀ : W₀)
    {U : Scheme.{0}} (j : U ⟶ bcW₀ D e j₀ φ) [Etale j] [IsAffine U] (y : U)
    (hy : pullback.fst j₀ _ (j y) = w₀)
    (hz : ∀ q, q ≠ 2 → (bcHigher D e φ q).map (shriekGenMap ℓ (bcJ₀ D e j₀ φ) j ν) = 0)
    (τ : (bcHigher D e φ 2).obj (shriekGen ℓ (bcJ₀ D e j₀ φ) ν) ⟶
      const (Spec (.of B')) (Lam ℓ ν))
    (β : const (Spec (.of B')) (Lam ℓ ν) ⟶ (bcHigher D e φ 2).obj (shriekGen ℓ (bcJ₀ D e j₀ φ) ν))
    (hβ : Mono β)
    (hm : ((bcHigher D e φ 2).map (shriekGenMap ℓ (bcJ₀ D e j₀ φ) j ν) ≫ τ) ≫ β =
      (bcHigher D e φ 2).map (shriekGenMap ℓ (bcJ₀ D e j₀ φ) j ν)) :
    RelStepConclusionAt ℓ D e j₀ φ ν w₀ := by
  let m := (bcHigher D e φ 2).map (shriekGenMap ℓ (bcJ₀ D e j₀ φ) j ν)
  let E : shriekGen ℓ (𝟙 (Spec (.of B'))) ν ≅ const (Spec (.of B')) (Lam ℓ ν) :=
    shriekGenConstIso ℓ (𝟙 (Spec (.of B'))) ν
  let : Mono β := hβ
  have hfac : ((m ≫ τ) ≫ E.inv) ≫ (E.hom ≫ β) = m := by
    rw [Category.assoc (m ≫ τ) E.inv (E.hom ≫ β), E.inv_hom_id_assoc]
    exact hm
  exact ⟨U, j, inferInstance, y, inferInstance, hy, hz, (m ≫ τ) ≫ E.inv,
    E.hom ≫ β, inferInstance, hfac⟩

private theorem degrees_ne_two {P : ℕ → Prop} (h₀ : P 0) (h₁ : P 1)
    (hgt : ∀ q, 2 < q → P q) (q : ℕ) (hq : q ≠ 2) : P q := by
  rcases (by omega : q = 0 ∨ q = 1 ∨ 2 < q) with rfl | rfl | h
  · exact h₀
  · exact h₁
  · exact hgt q h

private theorem exists_common_refinement_with_zero_degrees {C : Type*} [Category* C]
    [IsCofilteredOrEmpty C] {I : Type*} (obj : I → C)
    (hcof : ∀ V : C, ∃ i, Nonempty (obj i ⟶ V)) (P : ℕ → I → Prop)
    (hmono : ∀ q {i j}, (obj j ⟶ obj i) → P q i → P q j)
    (hz : ∀ q, q ≠ 2 → ∃ i, P q i) (hgt : ∀ i q, 2 < q → P q i) (V : C) :
    ∃ k, Nonempty (obj k ⟶ V) ∧ ∀ q, q ≠ 2 → P q k := by
  obtain ⟨i₀, hz₀⟩ := hz 0 (by decide)
  obtain ⟨i₁, hz₁⟩ := hz 1 (by decide)
  obtain ⟨P₀, p₀, p₁, _⟩ := IsCofilteredOrEmpty.cone_objs (obj i₀) (obj i₁)
  obtain ⟨Q, p, pV, _⟩ := IsCofilteredOrEmpty.cone_objs P₀ V
  obtain ⟨k, ⟨r⟩⟩ := hcof Q
  have hz0k : P 0 k := hmono 0 (i := i₀) (j := k) (r ≫ p ≫ p₀) hz₀
  have hz1k : P 1 k := hmono 1 (i := i₁) (j := k) (r ≫ p ≫ p₁) hz₁
  exact ⟨k, ⟨r ≫ pV⟩, degrees_ne_two hz0k hz1k (hgt k)⟩

private theorem exists_zero_refinement_of_neighbourhood (ℓ : ℕ) [Fact ℓ.Prime]
    {K : Type} [Field K] [IsSepClosed K] {B : Type} [CommRing B] {B' : Type} [CommRing B']
    (D : ElemFibData B) {W : Scheme.{0}} (e : W ⟶ D.X) [IsOpenImmersion e]
    {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W) [Etale j₀] (φ : B →+* B') (ν : ℕ)
    (a : Spec (.of K) ⟶ bcW₀ D e j₀ φ) (N : I₀ a → ANbhd a)
    (hcof : ∀ V : Nbhd a, ∃ i, Nonempty ((N i).1 ⟶ V))
    (hz : ∀ q : ℕ, q ≠ 2 → ∃ i : I₀ a,
      (bcHigher D e φ q).map (shriekGenMap ℓ (bcJ₀ D e j₀ φ) (N i).1.1.hom ν) = 0)
    (hgt : ∀ (i : I₀ a) (q : ℕ), 2 < q →
      (bcHigher D e φ q).map (shriekGenMap ℓ (bcJ₀ D e j₀ φ) (N i).1.1.hom ν) = 0)
    (V : Nbhd a) :
    ∃ i : I₀ a, Nonempty ((N i).1 ⟶ V) ∧ ∀ q, q ≠ 2 →
      (bcHigher D e φ q).map (shriekGenMap ℓ (bcJ₀ D e j₀ φ) (N i).1.1.hom ν) = 0 := by
  let P (q : ℕ) (i : I₀ a) : Prop :=
    (bcHigher D e φ q).map (shriekGenMap ℓ (bcJ₀ D e j₀ φ) (N i).1.1.hom ν) = 0
  have hmono (q : ℕ) {i j : I₀ a} (v : (N j).1 ⟶ (N i).1) (hi : P q i) : P q j :=
    mapZero_of_neighbourhood_refinement ℓ (bcJ₀ D e j₀ φ) (N i).1.1.hom (N j).1.1.hom
      v.1.left (nbhd_w a v).symm ν (bcHigher D e φ q) hi
  exact exists_common_refinement_with_zero_degrees (fun i => (N i).1) hcof P hmono hz hgt V

set_option maxHeartbeats 800000 in
private theorem strictLocal_of_stationary_family (ℓ : ℕ) [Fact ℓ.Prime]
    {K : Type} [Field K] [IsAlgClosed K] {B : Type} [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] (hℓ : (ℓ : K) ≠ 0) (D : ElemFibData B) {W : Scheme.{0}}
    (e : W ⟶ D.X) [IsOpenImmersion e] [IsAffine W]
    (u : W ⟶ Spec (.of (Polynomial B))) [Etale u]
    (hu : e ≫ D.f = u ≫ piA1 B) (hπ : e ≫ D.π = u ≫ P1.ιU B)
    {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W) [Etale j₀] [IsAffine W₀]
    (w₀ : W₀) (hw₀ : IsClosed ({w₀} : Set W₀)) (s : Spec (.of K) ⟶ Spec (.of B))
    (hs : s ≫ Spec.map (CommRingCat.ofHom (algebraMap K B)) = 𝟙 _)
    (hws : (j₀ ≫ e ≫ D.f) w₀ = s default) (ν : ℕ)
    (a : Spec (.of K) ⟶ bcW₀ D e j₀ (algebraMap B (OSh s)))
    (hap : pullback.fst j₀ _ (a default) = w₀)
    (huq : ∀ y : bcW₀ D e j₀ (algebraMap B (OSh s)),
      pullback.fst j₀ _ y = w₀ → y = a default)
    (N : I₀ a → ANbhd a) (hcof : ∀ V : Nbhd a, ∃ i, Nonempty ((N i).1 ⟶ V))
    (hz : let φ := algebraMap B (OSh s)
      ∀ q : ℕ, q ≠ 2 → ∃ i : I₀ a,
        (bcHigher D e φ q).map (shriekGenMap ℓ (bcJ₀ D e j₀ φ) (N i).1.1.hom ν) = 0)
    (hzHigher : let φ := algebraMap B (OSh s)
      ∀ (i : I₀ a) (q : ℕ), 2 < q →
        (bcHigher D e φ q).map (shriekGenMap ℓ (bcJ₀ D e j₀ φ) (N i).1.1.hom ν) = 0) :
    RelStepConclusionAt ℓ D e j₀ (algebraMap B (OSh s)) ν w₀ := by
  let φ := algebraMap B (OSh s)
  let X := bcW₀ D e j₀ φ
  obtain ⟨τ, U₂, j₂, _, y₂, _, hy₂, h₂⟩ :=
    relStep_image2_stable_strictHenselization ℓ hℓ D e u hu hπ j₀ w₀ hw₀ s hs hws ν
  obtain ⟨b₂, hb₂, _⟩ := exists_rational_lift_etale a j₂ y₂ (huq _ hy₂)
  obtain ⟨k, ⟨r⟩, hzFinal⟩ := exists_zero_refinement_of_neighbourhood ℓ D e j₀ φ ν a N
    hcof hz hzHigher (affineNbhdOf a j₂ b₂ hb₂).1
  let obj := (N k).1
  let U := obj.1.left
  let j := obj.1.hom
  let y := obj.2.left (default : Spec (.of K))
  have et : Etale j := obj.1.prop
  have af : IsAffine U := (N k).2
  have hy : pullback.fst j₀ _ (j y) = w₀ := by
    have h := congrArg (fun g : Spec (.of K) ⟶ X => g default) (Over.w obj.2)
    exact (congrArg _ h).trans hap
  obtain ⟨_, β, _, hβ, hm⟩ := @h₂ U j et af y hy r.1.left (nbhd_w a r).symm
  exact @relStepConclusionAt_of_constant_factor ℓ _ B _ D W e _ W₀ j₀ _ (OSh s) _ φ ν w₀
    U j et af y hy hzFinal τ β hβ hm

/-- The relative step over the strict henselization of an algebraic point -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime]
    {K : Type} [Field K] [IsAlgClosed K] {B : Type} [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] (hℓ : (ℓ : K) ≠ 0) (D : ElemFibData B) {W : Scheme.{0}}
    (e : W ⟶ D.X) [IsOpenImmersion e] [IsAffine W]
    (u : W ⟶ Spec (.of (Polynomial B))) [Etale u]
    (hu : e ≫ D.f = u ≫ piA1 B) (hπ : e ≫ D.π = u ≫ P1.ιU B)
    {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W) [Etale j₀] [IsAffine W₀]
    (w₀ : W₀) (hw₀ : IsClosed ({w₀} : Set W₀)) (s : Spec (.of K) ⟶ Spec (.of B))
    (hs : s ≫ Spec.map (CommRingCat.ofHom (algebraMap K B)) = 𝟙 _)
    (hws : (j₀ ≫ e ≫ D.f) w₀ = s default) (ν : ℕ) :
    RelStepConclusionAt ℓ D e j₀ (algebraMap B (OSh s)) ν w₀ := by
  obtain ⟨a, hap, huq⟩ := exists_rational_neighbourhood_base D e j₀ w₀ hw₀ s hs hws
  choose N hN hCS using fun i : I₀ a =>
    constructible_neighbourhood_refinement ℓ hℓ D e j₀ s ν a ((J₀ a).obj i)
  have hcof (V : Nbhd a) : ∃ i : I₀ a, Nonempty ((N i).1 ⟶ V) := by
    obtain ⟨i, ⟨r⟩⟩ := exists_small_neighbourhood_mapping a V
    exact ⟨i, ⟨(hN i).some ≫ r⟩⟩
  have hℓB : IsUnit (ℓ : B) := by
    simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hℓ).map (algebraMap K B)
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  exact strictLocal_of_stationary_family ℓ hℓ D e u hu hπ j₀ w₀ hw₀ s hs hws ν a hap huq N hcof
    (fun q hq => exists_zero_in_constructible_family ℓ hℓB D e u hu j₀ w₀ hw₀ s hws ν a huq N hcof q hq
      (fun i => ⟨(hCS i q).1, (hCS i q).2.1⟩))
    (fun i q hq => (hCS i q).2.2 hq)

end WeilConjectures.Etale
end

end
