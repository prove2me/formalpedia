-- Prove2me | solution 1 for WeilConjectures.Etale.exists_stable_trace_image_iso_of_stalk_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T23:11:06.626012+00:00
-- url     : https://prove2.me/submissions/4b0fc1a0-cfd2-4cf9-a531-aef90f2b58ce

import Mathlib
import Definitions.hex_96.hex_93.Def_WeilConjectures_HigherDirectImage_SpConst
import Theorems.hex_da.hex_34.Thm_WeilConjectures_Etale_isConstructibleTorsion_image
import Theorems.hex_7d.hex_e4.Thm_WeilConjectures_Etale_epi_of_surjective_closedStalk
import Theorems.hex_e3.hex_05.Thm_WeilConjectures_Etale_exists_eq_zero_of_filtered_constructible_images
import Theorems.hex_f1.hex_b6.Thm_WeilConjectures_Etale_sheafFiber_geomPt_eq_zero_of_algPt
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_stable_trace_image_iso_of_stalk_bounds`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.Etale

private theorem finite_image_stalk {S : Scheme.{0}} (p : (smallEtaleSiteTopology S).Point.{0})
    {F G : SmallEtaleAbelianSheaf S} (m : F ⟶ G) :
    Nonempty (ToType ((sf p).obj (Limits.image m)) ≃ Set.range ((sf p).map m)) := by
  let Φ := sf p
  let a := Φ.map (factorThruImage m)
  let b := Φ.map (Limits.image.ι m)
  have hfac : a ≫ b = Φ.map m := by rw [← Functor.map_comp, Limits.image.fac]
  have ha : Function.Surjective a := (AddCommGrpCat.epi_iff_surjective _).mp inferInstance
  have hb : Function.Injective b := (AddCommGrpCat.mono_iff_injective _).mp inferInstance
  have hrange : Set.range b = Set.range (Φ.map m) := by
    rw [← hfac]
    change Set.range b = Set.range (b ∘ a)
    exact (ha.range_comp b).symm
  exact ⟨(Equiv.ofInjective b hb).trans (Equiv.setCongr hrange)⟩

/-- Stabilization of trace images in a directed family over a strictly henselian base -/
theorem _root_.solution
    {R : Type} [CommRing R] [HenselianLocalRing R] [IsSepClosed (IsLocalRing.ResidueField R)]
    [TopologicalSpace.NoetherianSpace (Spec (.of R))]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (c : R →+* Ω)
    (hc : ∀ r : R, c r = 0 ↔ r ∈ IsLocalRing.maximalIdeal R)
    {J : Type} [Preorder J] [Nonempty J] (hdir : ∀ i j : J, ∃ k, k ≤ i ∧ k ≤ j)
    {M : SmallEtaleAbelianSheaf (Spec (.of R))} (hM : IsConstructibleTorsion M)
    (F : J → SmallEtaleAbelianSheaf (Spec (.of R))) (hF : ∀ i, IsConstructibleTorsion (F i))
    (m : ∀ i, F i ⟶ M) (hfac : ∀ {i j}, j ≤ i → ∃ a : F j ⟶ F i, a ≫ m i = m j)
    (A : Ab.{1}) [Finite (ToType A)] (hA : IsConstructibleTorsion (const (Spec (.of R)) A))
    (τ : M ⟶ const (Spec (.of R)) A)
    (hs : ∀ i, Function.Surjective ((sf (Scheme.pointSmallEtale
      (Spec.map (CommRingCat.ofHom c)))).map (m i ≫ τ)))
    (hb : ∀ x : Spec (.of R), ∃ i,
      let f := (sf (Scheme.pointSmallEtale (algPt _ x))).map (m i)
      Finite (Set.range f) ∧ Nat.card (Set.range f) ≤ Nat.card (ToType A)) :
    ∃ i, ∀ j ≤ i, IsIso (Limits.image.ι (m j) ≫ τ) := by
  classical
  let S := Spec (.of R)
  let γ (i : J) := Limits.image.ι (m i) ≫ τ
  let K (i : J) := kernel (γ i)
  let u (i : J) := kernel.ι (γ i) ≫ Limits.image.ι (m i)
  have hK (i : J) : IsConstructibleTorsion (K i) :=
    isConstructibleTorsion_kernel _ (isConstructibleTorsion_image (m i) (hF i) hM) hA
  have hepi (i : J) : Epi (γ i) := by
    let Φ := sf (Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom c)))
    have h : m i ≫ τ = factorThruImage (m i) ≫ γ i := by
      dsimp only [γ]
      rw [← Category.assoc, Limits.image.fac]
    have h' := hs i
    rw [h, Functor.map_comp] at h'
    exact epi_of_surjective_closedStalk c hc A _ (fun x => by
      obtain ⟨y, hy⟩ := h' x
      exact ⟨Φ.map (factorThruImage (m i)) y, hy⟩)
  have hm (i j : J) (h : j ≤ i) : ∃ f : K j ⟶ K i, f ≫ u i = u j := by
    obtain ⟨a, ha⟩ := hfac h
    let b : Limits.image (m j) ⟶ Limits.image (m i) := Limits.image.lift
      { I := Limits.image (m i)
        m := Limits.image.ι (m i)
        e := a ≫ factorThruImage (m i)
        fac := by rw [Category.assoc, Limits.image.fac, ha] }
    have hf : b ≫ Limits.image.ι (m i) = Limits.image.ι (m j) := Limits.image.lift_fac _
    have hg : b ≫ γ i = γ j := by
      dsimp only [γ]
      rw [← Category.assoc, hf]
    let v := kernel.lift (γ i) (kernel.ι (γ j) ≫ b) (by
      rw [Category.assoc, hg, kernel.condition])
    refine ⟨v, ?_⟩
    dsimp only [u]
    rw [← Category.assoc, kernel.lift_ι, Category.assoc, hf]
  have hd i j : ∃ k, (∃ v : K k ⟶ K i, v ≫ u i = u k) ∧
      ∃ w : K k ⟶ K j, w ≫ u j = u k := by
    obtain ⟨k, hi, hj⟩ := hdir i j
    exact ⟨k, hm i k hi, hm j k hj⟩
  have hp (x : S) : ∃ i, (sf (Scheme.pointSmallEtale (geomPt S x))).map (u i) = 0 := by
    let p := Scheme.pointSmallEtale (algPt S x)
    let Φ := sf p
    obtain ⟨i, hi, hcard⟩ := hb x
    obtain ⟨e⟩ := finite_image_stalk p (m i)
    let : Finite (Set.range (Φ.map (m i))) := hi
    let : Finite (ToType (Φ.obj (Limits.image (m i)))) := Finite.of_equiv _ e.symm
    let : Fintype (ToType (Φ.obj (Limits.image (m i)))) := Fintype.ofFinite _
    let E := Equiv.ofBijective _ (WeilConjectures.HigherDirectImage.Sp.bijective_constGerm (algPt S x) A)
    let : Finite (ToType (Φ.obj (const S A))) := Finite.of_equiv _ E
    let : Fintype (ToType (Φ.obj (const S A))) := Fintype.ofFinite _
    have : Epi (γ i) := hepi i
    have hsurj : Function.Surjective (Φ.map (γ i)) :=
      (AddCommGrpCat.epi_iff_surjective _).mp inferInstance
    have hinj : Function.Injective (Φ.map (γ i)) := by
      by_contra h
      have h₁ := Nat.card_congr e
      have h₂ := Nat.card_congr E
      have h₃ := Fintype.card_lt_of_surjective_not_injective _ hsurj h
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, h₁, ← h₂] at h₃
      exact (not_lt_of_ge hcard) h₃
    have : Mono (Φ.map (γ i)) := (AddCommGrpCat.mono_iff_injective _).2 hinj
    let : Φ.Additive := Functor.additive_of_preserves_binary_products Φ
    have hzero : Φ.map (kernel.ι (γ i)) = 0 := by
      rw [← cancel_mono (Φ.map (γ i)), ← Functor.map_comp, kernel.condition, Functor.map_zero, zero_comp]
    refine ⟨i, sheafFiber_geomPt_eq_zero_of_algPt x (u i) ?_⟩
    change Φ.map (u i) = 0
    dsimp only [u]
    rw [Functor.map_comp, hzero, zero_comp]
  obtain ⟨i, hi⟩ := exists_eq_zero_of_filtered_constructible_images hM K hK u hd hp
  refine ⟨i, fun j hj => ?_⟩
  obtain ⟨v, hv⟩ := hm i j hj
  have hj' : u j = 0 := by rw [← hv, hi, comp_zero]
  have hn : kernel.ι (γ j) = 0 := by
    rw [← cancel_mono (Limits.image.ι (m j)), zero_comp]
    exact hj'
  have : Mono (γ j) := Abelian.mono_of_kernel_ι_eq_zero _ hn
  have : Epi (γ j) := hepi j
  exact isIso_of_mono_of_epi (γ j)

end WeilConjectures.Etale
end

end
