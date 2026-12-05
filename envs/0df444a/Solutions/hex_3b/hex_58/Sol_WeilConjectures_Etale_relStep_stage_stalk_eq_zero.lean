-- Prove2me | solution 1 for WeilConjectures.Etale.relStep_stage_stalk_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T02:23:55.283857+00:00
-- url     : https://prove2.me/submissions/7667a40c-aada-4ccb-9729-bfe4af7f48bd

import Mathlib
import Definitions.hex_5a.hex_e8.Def_WeilConjectures_Etale_ElemFibBaseChangePi
import Definitions.hex_d9.hex_35.Def_WeilConjectures_PoincareDuality_FundSuccCore
import Theorems.hex_ff.hex_68.Thm_WeilConjectures_Etale_fib_iso_nested
import Theorems.hex_5e.hex_f4.Thm_WeilConjectures_Etale_pullbackH_eq_zero_of_iso_square
import Theorems.hex_15.hex_4d.Thm_WeilConjectures_Etale_relStep_stalk_eq_zero_finiteType

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relStep_stage_stalk_eq_zero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FundSucc
open WeilConjectures.P1Proper.ElemFib
open WeilConjectures.PoincareDuality.AcycLocal (piA1 fibMap)

namespace WeilConjectures.Etale.RSSLtcr

theorem sq_symm {C : Type*} [Category C] {F F' U U' : C} (e₁ : F ≅ F') (e₂ : U ≅ U') (m : U ⟶ F)
    (m' : U' ⟶ F') (h : e₂.hom ≫ m' = m ≫ e₁.hom) : e₂.symm.hom ≫ m = m' ≫ e₁.symm.hom := by
  rw [Iso.symm_hom, Iso.symm_hom, Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

end WeilConjectures.Etale.RSSLtcr

open WeilConjectures WeilConjectures.Etale in

/-- Vanishing of stalks at a finite stage from vanishing on geometric fibres -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] (K : Type) [Field K]
    [PerfectField K] {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B] (hℓ : IsUnit (ℓ : B))
    (D : ElemFibData B) {W : Scheme.{0}} (e : W ⟶ D.X) [IsOpenImmersion e] [IsAffine W]
    (u : W ⟶ Spec (.of (Polynomial B))) [AlgebraicGeometry.Etale u] (hu : e ≫ D.f = u ≫ piA1 B)
    {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W) [AlgebraicGeometry.Etale j₀] [IsAffine W₀] {Bl O : Type} [CommRing Bl]
    [CommRing O] (φl : B →+* Bl) (hφl : φl.Etale) (φO : B →+* O) (v : Spec (.of O) ⟶ Spec (.of Bl))
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (t : Spec (.of Ω) ⟶ Spec (.of O))
    (hs : ∀ y : Ω, ∃ p : Polynomial Bl, p.map (Spec.preimage (t ≫ v)).hom ≠ 0 ∧
      (p.map (Spec.preimage (t ≫ v)).hom).eval y = 0)
    {iW₀ : bcW₀ D e j₀ φO ⟶ bcW₀ D e j₀ φl}
    (hw : IsPullback iW₀ (bcPi D e j₀ φO)
      (bcJ₀ D e j₀ φl ≫ bcE D e φl ≫ pullback.snd D.f (Spec.map (CommRingCat.ofHom φl))) v)
    {V U₂ : Scheme.{0}} (g : V ⟶ bcW₀ D e j₀ φl) [AlgebraicGeometry.Etale g] [IsAffine V]
    (j₂ : U₂ ⟶ bcW₀ D e j₀ φO) {x₂ : U₂ ⟶ V} (hH : IsPullback x₂ j₂ g iW₀) (ν : ℕ)
    (hres : ∀ v', 1 ≤ v' → v' ≤ 2 → ∀ y,
      pullbackH (fibMap t (bcPi D e j₀ φO) j₂) (Lam.{0} ℓ ν) v' y = 0) :
    ∀ q, q ≠ 2 → (Scheme.pointSmallEtale (t ≫ v)).sheafFiber.map
      ((RfShriek.higher (bcE D e φl) (pullback.snd D.f (Spec.map (CommRingCat.ofHom φl))) q).map
        (shriekGenMap ℓ (bcJ₀ D e j₀ φl) g ν)) = 0 := by
  classical
  let _ : Algebra K Bl := (φl.comp (algebraMap K B)).toAlgebra
  let _ : Algebra B Bl := φl.toAlgebra
  have : IsScalarTower K B Bl := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have : Algebra.Etale B Bl := hφl
  have : Algebra.FiniteType K Bl := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  have hℓl : IsUnit (ℓ : Bl) := by
    have := hℓ.map φl
    rwa [map_natCast] at this
  let Dl := WeilConjectures.Etale.elemFibBaseChange D φl
  have : IsAffineHom (pullback.fst D.f (Spec.map (CommRingCat.ofHom φl))) :=
    MorphismProperty.pullback_fst _ _ inferInstance
  have : IsAffineHom (pullback.fst e (pullback.fst D.f (Spec.map (CommRingCat.ofHom φl)))) :=
    MorphismProperty.pullback_fst _ _ inferInstance
  have : IsAffine (bcW D e φl) := isAffine_of_isAffineHom
    (pullback.fst e (pullback.fst D.f (Spec.map (CommRingCat.ofHom φl))))
  have : IsAffineHom (pullback.fst j₀ (pullback.fst e (pullback.fst D.f
      (Spec.map (CommRingCat.ofHom φl))))) := MorphismProperty.pullback_fst _ _ inferInstance
  have : IsAffine (bcW₀ D e j₀ φl) := isAffine_of_isAffineHom
    (pullback.fst j₀ (pullback.fst e (pullback.fst D.f (Spec.map (CommRingCat.ofHom φl)))))
  have hsm0 : SmoothOfRelativeDimension 1 (e ≫ D.f) := by
    rw [hu]
    have := WeilConjectures.TraceFormula.Finiteness.smoothOfRelativeDimension_SpecMap_C B
    exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (u ≫ piA1 B))
  have hsml : SmoothOfRelativeDimension 1 (bcE D e φl ≫ Dl.f) := by
    have := smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)
    exact MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1)
      ((IsPullback.of_hasPullback e _).paste_vert (IsPullback.of_hasPullback D.f _)) hsm0
  have : IsOpenImmersion (bcE D e φl : bcW D e φl ⟶ Dl.X) :=
    inferInstanceAs (IsOpenImmersion (pullback.snd _ _))
  obtain ⟨e₁, e₂, hsq⟩ := WeilConjectures.Etale.fib_iso_nested Dl.f (bcE D e φl) (bcJ₀ D e j₀ φl) g v t
    (bcPi D e j₀ φO) iW₀ hw j₂ x₂ hH
  have hEl : ∀ v', 1 ≤ v' → v' ≤ 2 → ∀ y, pullbackH (pullback.snd g
      (pullback.fst (bcJ₀ D e j₀ φl) (pullback.fst (bcE D e φl) (pullback.fst Dl.f (t ≫ v)))))
      (Lam.{0} ℓ ν) v' y = 0 := by
    intro v' h1 h2
    exact WeilConjectures.Etale.pullbackH_eq_zero_of_iso_square _
      (fibMap t (bcPi D e j₀ φO) j₂) e₁.symm e₂.symm (WeilConjectures.Etale.RSSLtcr.sq_symm e₁ e₂ _ _ hsq) _ v'
      (hres v' h1 h2)
  exact WeilConjectures.Etale.relStep_stalk_eq_zero_finiteType ℓ K hℓl Dl (bcE D e φl) (bcJ₀ D e j₀ φl) g
    (t ≫ v) hs ν hEl
end

end
