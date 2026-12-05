-- Prove2me | solution 1 for WeilConjectures.Etale.exists_etale_affineLine_bcW0
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:40:49.705068+00:00
-- url     : https://prove2.me/submissions/b7be1a64-d104-4f64-927f-340eb070f634

import Mathlib
import Definitions.hex_6d.hex_25.Def_WeilConjectures_PoincareDuality_AcycLocal
import Definitions.hex_d9.hex_35.Def_WeilConjectures_PoincareDuality_FundSuccCore
import Theorems.hex_b8.hex_f0.Thm_WeilConjectures_Etale_isPullback_iterated

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_etale_affineLine_bcW0`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
open WeilConjectures.PoincareDuality.FundSucc WeilConjectures.P1Proper.ElemFib
open WeilConjectures.PoincareDuality.AcycLocal (piA1)

open WeilConjectures WeilConjectures.Etale in

/-- An étale map to the affine line after base change -/
theorem _root_.solution {B : Type} [CommRing B] (D : ElemFibData B)
    {W : Scheme.{0}} (e : W ⟶ D.X) [IsOpenImmersion e] (u : W ⟶ Spec (.of B[X]))
    [AlgebraicGeometry.Etale u] (hu : e ≫ D.f = u ≫ piA1 B) {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W)
    [AlgebraicGeometry.Etale j₀] {O : Type} [CommRing O] (φ : B →+* O) :
    ∃ c : bcW₀ D e j₀ φ ⟶ Spec (.of O[X]), AlgebraicGeometry.Etale c ∧ c ≫ piA1 O = bcPi D e j₀ φ := by
  letI : Algebra B O := φ.toAlgebra
  letI : Algebra B[X] O[X] := Polynomial.algebra B O
  have hPO : IsPushout (CommRingCat.ofHom (algebraMap B O)) (CommRingCat.ofHom (algebraMap B B[X]))
      (CommRingCat.ofHom (algebraMap O O[X])) (CommRingCat.ofHom (algebraMap B[X] O[X])) :=
    CommRingCat.isPushout_of_isPushout B O B[X] O[X]
  have H : IsPullback (piA1 O) (Spec.map (CommRingCat.ofHom (mapRingHom φ)))
      (Spec.map (CommRingCat.ofHom φ)) (piA1 B) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ hPO
  have Hit := WeilConjectures.Etale.isPullback_iterated j₀ e D.f (Spec.map (CommRingCat.ofHom φ))
  rw [hu] at Hit
  let r : bcW₀ D e j₀ φ ⟶ Spec (.of B[X]) := pullback.fst j₀ _ ≫ j₀ ≫ u
  have hw : bcPi D e j₀ φ ≫ Spec.map (CommRingCat.ofHom φ) = r ≫ piA1 B := by
    have := Hit.w
    simp only [Category.assoc] at this ⊢
    exact this.symm
  let c : bcW₀ D e j₀ φ ⟶ Spec (.of O[X]) := H.lift (bcPi D e j₀ φ) r hw
  have hc1 : c ≫ piA1 O = bcPi D e j₀ φ := H.lift_fst _ _ _
  have hc2 : c ≫ Spec.map (CommRingCat.ofHom (mapRingHom φ)) = r := H.lift_snd _ _ _
  have Hc : IsPullback c (pullback.fst j₀ _) (Spec.map (CommRingCat.ofHom (mapRingHom φ)))
      (j₀ ≫ u) := by
    refine IsPullback.of_right (h₁₂ := piA1 O) (h₂₂ := piA1 B) (v₁₃ := Spec.map (CommRingCat.ofHom φ))
      ?_ hc2 H
    rw [hc1]
    have := Hit.flip
    simpa only [Category.assoc] using this
  exact ⟨c, MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Etale) Hc.flip inferInstance, hc1⟩
end

end
