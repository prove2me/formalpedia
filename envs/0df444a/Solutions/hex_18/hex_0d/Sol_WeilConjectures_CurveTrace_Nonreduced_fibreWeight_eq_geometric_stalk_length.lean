-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.fibreWeight_eq_geometric_stalk_length
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:21:21.604424+00:00
-- url     : https://prove2.me/submissions/b0e4f88b-031f-4295-8fa4-340c58d30ced

import Mathlib
import Theorems.hex_77.hex_f4.Thm_WeilConjectures_Etale_TraceFlat_fibreWeight_eq_finrank_of_spec

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.fibreWeight_eq_geometric_stalk_length`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.CurveTrace.Nonreduced

private theorem local_length_eq_finrank
    (K A : Type*) [Field K] [IsAlgClosed K] [CommRing A] [IsLocalRing A]
    [Algebra K A] [Module.Finite K A] [IsLocalHom (algebraMap K A)] :
    Module.length A A = (Module.finrank K A : ℕ∞) := by
  let κ := IsLocalRing.ResidueField A
  have hsurj : Function.Surjective (algebraMap K κ) :=
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K)).2
  have hκ : Module.length K κ = 1 := by
    rw [Module.length_eq_of_surjective hsurj]
    exact Module.length_eq_one κ κ
  have hres : Module.length (IsLocalRing.ResidueField K) κ = 1 := by
    have h := Module.length_eq_of_surjective
      (S := K) (R := IsLocalRing.ResidueField K) (M := κ)
      (IsLocalRing.residue_surjective (R := K))
    exact h.symm.trans hκ
  have h := IsLocalRing.length_restrictScalars K A A
  rw [hres, mul_one, Module.length_eq_finrank K A] at h
  exact h.symm

private theorem fibreWeight_eq_local_length_of_spec
    {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
    {K : Type} [Field K] [IsAlgClosed K]
    (s : Spec (.of K) ⟶ Y) (t : FibPt f s)
    {B : CommRingCat.{0}} (ψ : CommRingCat.of K ⟶ B)
    (hfin : ψ.hom.Finite) (e : pullback s f ≅ Spec B)
    (he : e.hom ≫ Spec.map ψ = pullback.fst s f) :
    letI : Algebra K B := ψ.hom.toAlgebra
    let q : PrimeSpectrum B := (geometricLift f s t ≫ e.hom) default
    letI : q.asIdeal.IsPrime := q.isPrime
    let L := Localization.AtPrime q.asIdeal
    fibreWeight f s t = (Module.length L L).toNat := by
  letI : Algebra K B := ψ.hom.toAlgebra
  letI : Module.Finite K B := hfin
  letI : IsArtinianRing B := isArtinian_of_tower K inferInstance
  let q : PrimeSpectrum B := (geometricLift f s t ≫ e.hom) default
  let L := Localization.AtPrime q.asIdeal
  letI : Algebra.QuasiFinite K L := inferInstance
  letI : Module.Finite K L := Module.Finite.of_quasiFinite
  letI : IsLocalHom (algebraMap K L) := ⟨fun a ha => isUnit_iff_ne_zero.mpr (fun hz => by
    subst a
    exact not_isUnit_zero (by simpa only [map_zero] using ha))⟩
  have hlen : Module.length L L = (Module.finrank K L : ℕ∞) :=
    local_length_eq_finrank K L
  have hweight := fibreWeight_eq_finrank_of_spec f s t ψ hfin e he
  change fibreWeight f s t = (Module.length L L).toNat
  calc
    fibreWeight f s t = Module.finrank K L := hweight.symm
    _ = (Module.length L L).toNat := by rw [hlen]; simp

private theorem ringLength_congr {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    Module.length R R = Module.length S S := by
  rw [Module.length_eq_height, Module.length_eq_height]
  change Order.height (⊤ : Ideal R) = Order.height (⊤ : Ideal S)
  simpa only [OrderIso.map_top] using
    (Order.height_orderIso e.idealComapOrderIso (⊤ : Ideal S))

/-- The weight of the finite trace is the length of the geometric fibre -/
theorem _root_.solution
    {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
    {K : Type} [Field K] [IsAlgClosed K]
    (s : Spec (.of K) ⟶ Y) (t : FibPt f s) :
    let x : ↥(pullback f s) := (geometricLift f s t ≫ (pullbackSymmetry s f).hom) default
    fibreWeight f s t =
      (Module.length ((pullback f s).presheaf.stalk x) ((pullback f s).presheaf.stalk x)).toNat := by
  let Z := pullback s f
  let p : Z ⟶ Spec (.of K) := pullback.fst s f
  have : IsFinite p := inferInstanceAs (IsFinite (pullback.fst s f))
  have : IsAffine Z := isAffine_of_isAffineHom p
  let B := Γ(Z, ⊤)
  let e := Z.isoSpec
  let ψ := Spec.preimage (e.inv ≫ p)
  have hψ : Spec.map ψ = e.inv ≫ p := Spec.map_preimage _
  have hf : IsFinite (Spec.map ψ) := hψ.symm ▸ inferInstanceAs (IsFinite (e.inv ≫ p))
  have hfin : ψ.hom.Finite := (IsFinite.SpecMap_iff ψ).mp hf
  have he : e.hom ≫ Spec.map ψ = p := by rw [hψ, e.hom_inv_id_assoc]
  let x : Z := geometricLift f s t default
  let q : PrimeSpectrum B := e.hom x
  let a := (pullbackSymmetry s f).hom
  let y := a x
  have : IsIso (a.stalkMap x) := inferInstanceAs (IsIso ((pullbackSymmetry s f).hom.stalkMap x))
  have : IsIso (e.hom.stalkMap x) := inferInstance
  let e₁ := (asIso (a.stalkMap x)).commRingCatIsoToRingEquiv
  let e₂ := (asIso (e.hom.stalkMap x)).symm.commRingCatIsoToRingEquiv
  let e₃ := (Spec.stalkIso B q).commRingCatIsoToRingEquiv
  have hw := fibreWeight_eq_local_length_of_spec f s t ψ hfin e he
  change fibreWeight f s t =
    (Module.length ((pullback f s).presheaf.stalk y) ((pullback f s).presheaf.stalk y)).toNat
  exact hw.trans (congrArg ENat.toNat (ringLength_congr (e₁.trans (e₂.trans e₃))).symm)

end WeilConjectures.CurveTrace.Nonreduced
end

end
