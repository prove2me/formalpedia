-- Prove2me | solution 1 for WeilConjectures.Etale.relStep_image2_stable_strictHenselization
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T11:54:19.272808+00:00
-- url     : https://prove2.me/submissions/7d552117-729c-4a46-8d25-1165abb1a174

import Mathlib
import Definitions.hex_36.hex_e0.Def_WeilConjectures_Etale_RSStrict_ConstructibleNeighbourhoodRefinementDefs
import Definitions.hex_ff.hex_49.Def_WeilConjectures_Etale_ConstructibleTorsionStratification
import Definitions.hex_e7.hex_d1.Def_WeilConjectures_Etale_HenselNoethStrictHeavy
import Theorems.hex_71.hex_4d.Thm_WeilConjectures_Etale_RSStrict_constructible_neighbourhood_refinement
import Theorems.hex_33.hex_c5.Thm_WeilConjectures_Etale_RSStrict_exists_rational_lift_etale
import Theorems.hex_52.hex_7a.Thm_WeilConjectures_Etale_RSStrict_exists_rational_neighbourhood_base
import Theorems.hex_19.hex_9c.Thm_WeilConjectures_Etale_RSStrict_exists_small_neighbourhood_mapping
import Theorems.hex_e9.hex_e2.Thm_WeilConjectures_Etale_RSStrict_factor_through_image_of_refinement
import Theorems.hex_91.hex_94.Thm_WeilConjectures_Etale_RSStrict_finite_range_of_factor
import Theorems.hex_0d.hex_e5.Thm_WeilConjectures_Etale_RSStrict_genMap_factor_under_refinement
import Theorems.hex_7d.hex_e4.Thm_WeilConjectures_Etale_epi_of_surjective_closedStalk
import Theorems.hex_1c.hex_f0.Thm_WeilConjectures_Etale_exists_stable_trace_image_iso_of_stalk_bounds
import Theorems.hex_8d.hex_54.Thm_WeilConjectures_Etale_exists_trace_surjective_closedPoint_strictHenselization
import Theorems.hex_5d.hex_43.Thm_WeilConjectures_Etale_relStep_stalk_finite_image2_strictHenselization

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relStep_image2_stable_strictHenselization`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FundSucc
open WeilConjectures.P1Proper.ElemFib WeilConjectures.ProjLine
open WeilConjectures.PoincareDuality.AcycLocal (piA1 nbhd_w)

namespace WeilConjectures.Etale

open RSStrict

set_option maxHeartbeats 1000000 in

/-- The image of the degree-two generator map is stable over the strict henselization -/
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
    let φ := algebraMap B (OSh s)
    let X := bcW₀ D e j₀ φ
    let J := bcJ₀ D e j₀ φ
    let F := bcHigher D e φ 2
    let A := const (Spec (OSh s)) (Lam.{0} ℓ ν)
    ∃ (τ : F.obj (shriekGen ℓ J ν) ⟶ A)
      (U₀ : Scheme.{0}) (j : U₀ ⟶ X) (_ : Etale j) (y₀ : U₀),
      IsAffine U₀ ∧ pullback.fst j₀ _ (j y₀) = w₀ ∧
      ∀ {U : Scheme.{0}} (j' : U ⟶ X) [Etale j'] [IsAffine U] (y : U),
        pullback.fst j₀ _ (j' y) = w₀ → ∀ (k : U ⟶ U₀), k ≫ j = j' →
        let m := F.map (shriekGenMap ℓ J j' ν)
        IsIso (Limits.image.ι m ≫ τ) ∧
          ∃ β : A ⟶ F.obj (shriekGen ℓ J ν),
            Epi (m ≫ τ) ∧ Mono β ∧ (m ≫ τ) ≫ β = m := by
  classical
  intro φ X J F A
  let R := OSh s
  let c := (shToΩ s).hom
  have hc (r : R) : c r = 0 ↔ r ∈ IsLocalRing.maximalIdeal R :=
    (mem_maximalIdeal_iff s r).symm
  have hℓB : IsUnit (ℓ : B) := by
    simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hℓ).map (algebraMap K B)
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  obtain ⟨a, hpt, huq⟩ := exists_rational_neighbourhood_base D e j₀ w₀ hw₀ s hs hws
  obtain ⟨τ, hτ⟩ := exists_trace_surjective_closedPoint_strictHenselization ℓ K hℓB D e u hu hπ
    j₀ w₀ hw₀ s hws ν
  let I := I₀ a
  have hI : Nonempty I := IsCofiltered.nonempty (C := I)
  choose N hN hCS using fun i : I =>
    constructible_neighbourhood_refinement ℓ hℓ D e j₀ s ν a ((J₀ a).obj i)
  let obj (i : I) := (N i).1
  let Xn (i : I) := (obj i).1.left
  let jn (i : I) := (obj i).1.hom
  let yn (i : I) := (obj i).2.left (default : Spec (.of K))
  have etn (i : I) : Etale (jn i) := (obj i).1.prop
  have afn (i : I) : IsAffine (Xn i) := (N i).2
  have hpN (i : I) : pullback.fst j₀ _ (jn i (yn i)) = w₀ := by
    have h := congrArg (fun g : Spec (.of K) ⟶ X => g default) (Over.w (obj i).2)
    exact (congrArg _ h).trans hpt
  have hcof (V : Nbhd a) : ∃ i : I, Nonempty (obj i ⟶ V) := by
    obtain ⟨i, ⟨r⟩⟩ := exists_small_neighbourhood_mapping a V
    exact ⟨i, ⟨(hN i).some ≫ r⟩⟩
  let : Preorder I :=
    { le := fun i j => Nonempty (obj i ⟶ obj j)
      le_refl := fun i => ⟨𝟙 (obj i)⟩
      le_trans := fun _ _ _ a b => ⟨a.some ≫ b.some⟩ }
  have hdir (i j : I) : ∃ k : I, k ≤ i ∧ k ≤ j := by
    obtain ⟨V, ri, rj, _⟩ := IsCofilteredOrEmpty.cone_objs (obj i) (obj j)
    obtain ⟨k, ⟨r⟩⟩ := hcof V
    exact ⟨k, ⟨r ≫ ri⟩, ⟨r ≫ rj⟩⟩
  let M := F.obj (shriekGen ℓ J ν)
  let source (i : I) := F.obj (shriekGen ℓ (jn i ≫ J) ν)
  let m (i : I) : source i ⟶ M := F.map (shriekGenMap ℓ J (jn i) ν)
  have hfac {i j : I} (h : j ≤ i) : ∃ g : source j ⟶ source i, g ≫ m i = m j := by
    obtain ⟨r⟩ := h
    obtain ⟨g, hg⟩ := genMap_factor_under_refinement ℓ J (jn i) (jn j) r.1.left
      (nbhd_w a r).symm ν
    exact ⟨F.map g, by rw [← Functor.map_comp, hg]⟩
  let n := ℓ ^ (ν + 1)
  have : NeZero n := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  have : Finite (ToType (Lam.{0} ℓ ν)) := by
    change Finite (ULift.{1} (ZMod n))
    infer_instance
  have hcard : Nat.card (ToType (Lam.{0} ℓ ν)) = n := by
    change Nat.card (ULift.{1} (ZMod n)) = n
    rw [Nat.card_congr Equiv.ulift, Nat.card_zmod]
  have hi (x : Spec (OSh s)) : ∃ i : I,
      let h := (sf (Scheme.pointSmallEtale (algPt _ x))).map (m i)
      Finite (Set.range h) ∧ Nat.card (Set.range h) ≤ Nat.card (ToType (Lam.{0} ℓ ν)) := by
    obtain ⟨V, j, hej, y, hv, hy, H, _⟩ :=
      relStep_stalk_finite_image2_strictHenselization ℓ K hℓB D e u hu j₀ w₀ hw₀ s hws ν x
    have hya : j y = a default := huq _ hy
    obtain ⟨b, hb, _⟩ := exists_rational_lift_etale a j y hya
    obtain ⟨i, ⟨r⟩⟩ := hcof (affineNbhdOf a j b hb).1
    obtain ⟨g, hg⟩ := genMap_factor_under_refinement ℓ J j (jn i) r.1.left (nbhd_w a r).symm ν
    let Sx := (Scheme.pointSmallEtale (algPt _ x)).sheafFiber (A := Ab.{1})
    have w : Sx.map (F.map g) ≫ Sx.map (F.map (shriekGenMap ℓ J j ν)) = Sx.map (m i) := by
      rw [← Functor.map_comp, ← Functor.map_comp, hg]
    refine ⟨i, ?_⟩
    change Finite (Set.range (Sx.map (m i))) ∧
      Nat.card (Set.range (Sx.map (m i))) ≤ Nat.card (ToType (Lam.{0} ℓ ν))
    rw [hcard]
    exact finite_range_of_factor _ _ _ w n H
  have hconsA : IsConstructibleTorsion A :=
    isConstructibleTorsion_constant _ (Lam.{0} ℓ ν)
  obtain ⟨i, hi⟩ := exists_stable_trace_image_iso_of_stalk_bounds c hc hdir
    ((hCS hI.some 2).2.1) source (fun i => (hCS i 2).1) m (fun h => hfac h)
    (Lam.{0} ℓ ν) hconsA τ
    (fun i => @hτ K _ _ c hc (Xn i) (jn i) (etn i) (afn i) (yn i) (hpN i)) hi
  have : IsIso (Limits.image.ι (m i) ≫ τ) := hi i le_rfl
  refine ⟨τ, Xn i, jn i, etn i, yn i, afn i, hpN i, ?_⟩
  intro V j' hj' hfV y hy k hk
  let f := F.map (shriekGenMap ℓ J j' ν)
  obtain ⟨g, hg⟩ := genMap_factor_under_refinement ℓ J (jn i) j' k hk ν
  have hf : F.map g ≫ m i = f := by rw [← Functor.map_comp, hg]
  have he : Epi (f ≫ τ) := epi_of_surjective_closedStalk c hc (Lam.{0} ℓ ν)
    (f ≫ τ) (hτ c hc j' y hy)
  obtain ⟨hi', β, hβ, hfβ⟩ := factor_through_image_of_refinement f (m i) (F.map g) hf τ
  exact ⟨hi', β, he, hβ, hfβ⟩

end WeilConjectures.Etale
end

end
