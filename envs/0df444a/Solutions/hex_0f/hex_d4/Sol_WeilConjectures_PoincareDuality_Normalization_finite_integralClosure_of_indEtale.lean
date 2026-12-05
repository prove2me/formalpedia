-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.Normalization.finite_integralClosure_of_indEtale
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:14:35.253284+00:00
-- url     : https://prove2.me/submissions/6e421093-0b49-47eb-811c-9a56707a3ac3

import Mathlib
import Definitions.hex_5a.hex_67.Def_WeilConjectures_PoincareDuality_AcycLocalNormalization

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.Normalization.finite_integralClosure_of_indEtale`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace WeilConjectures.PoincareDuality.Normalization

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Core

open Polynomial TensorProduct

variable {C D : Type} [CommRing C] [IsDomain C] [CommRing D] [Algebra C D]
  (q : Ideal D) [q.IsPrime]

variable (R : Type) [CommRing R] [Algebra C R] [Algebra.Etale C R]

end Core

/-- Finite normalization passes to quotients of ind-étale algebras -/
theorem _root_.solution {C D : Type} [CommRing C] [IsDomain C] [CommRing D]
    [Algebra C D] [IsNoetherianRing D] (hC : FiniteNormalization C) (hD : IndEtale C D)
    (q : Ideal D) [q.IsPrime] (hq : q.comap (algebraMap C D) = ⊥) :
    FiniteNormalization (D ⧸ q) := by
  classical
  unfold FiniteNormalization at *
  have hinj := injective_algebraMap_frac q hq

  let κ : FractionRing C →ₐ[C] FractionRing (D ⧸ q) :=
    IsFractionRing.liftAlgHom (R := C) (A := C) (K := FractionRing C)
      (g := Algebra.ofId C (FractionRing (D ⧸ q))) hinj
  have hκ : ∀ c : C, κ (algebraMap C (FractionRing C) c) = algebraMap C (FractionRing (D ⧸ q)) c :=
    fun c ↦ IsFractionRing.lift_algebraMap hinj c

  obtain ⟨s, hs⟩ := hC.fg_top
  let S : Set (FractionRing (D ⧸ q)) :=
    (fun y : integralClosure C (FractionRing C) ↦ κ (y : FractionRing C)) '' (s : Set _)
  let N : Submodule (D ⧸ q) (FractionRing (D ⧸ q)) := Submodule.span (D ⧸ q) S
  have hNfg : N.FG := Submodule.fg_span (s.finite_toSet.image _)
  have hκN : ∀ y : integralClosure C (FractionRing C), κ (y : FractionRing C) ∈ N := by
    intro y
    have hy : y ∈ Submodule.span C (s : Set (integralClosure C (FractionRing C))) := by
      rw [hs]; trivial
    induction hy using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
    | zero => simp
    | add y z _ _ hy hz => simpa using N.add_mem hy hz
    | smul c y _ hy =>
      have : κ ((c • y : integralClosure C (FractionRing C)) : FractionRing C) =
          algebraMap C (D ⧸ q) c • κ (y : FractionRing C) := by
        rw [Subalgebra.coe_smul, map_smul, algebraMap_smul]
      rw [this]
      exact N.smul_mem _ hy

  have stage : ∀ (R : Type) [CommRing R] [Algebra C R] [Algebra.Etale C R] (f : R →ₐ[C] D),
      ∃ ρ : FractionRing C ⊗[C] R →ₐ[C] FractionRing (D ⧸ q),
        ∀ (k : FractionRing C) (r : R), ρ (k ⊗ₜ r) =
          κ k * algebraMap (D ⧸ q) (FractionRing (D ⧸ q)) (Ideal.Quotient.mk q (f r)) := by
    intro R _ _ _ f
    let π : R →ₐ[C] FractionRing (D ⧸ q) :=
      (IsScalarTower.toAlgHom C (D ⧸ q) (FractionRing (D ⧸ q))).comp
        ((Ideal.Quotient.mkₐ C q).comp f)
    exact ⟨Algebra.TensorProduct.lift κ π (fun _ _ ↦ Commute.all _ _), fun k r ↦ by
      simp [π, Algebra.TensorProduct.lift_tmul]⟩

  have step1 : ∀ x : FractionRing (D ⧸ q), ∃ (a : D ⧸ q) (c : C), c ≠ 0 ∧
      x * algebraMap C (FractionRing (D ⧸ q)) c = algebraMap (D ⧸ q) (FractionRing (D ⧸ q)) a := by
    intro x
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := D ⧸ q) x
    obtain ⟨db, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨R, _, _, _, f, hf⟩ := hD {db}
    obtain ⟨rb, hrb⟩ := hf db (Finset.mem_singleton_self _)
    obtain ⟨ρ, hρ⟩ := stage R f
    have halg : IsAlgebraic C (algebraMap (D ⧸ q) (FractionRing (D ⧸ q))
        (Ideal.Quotient.mk q db)) := by
      have hrb' : f rb = db := hrb
      have := (isAlgebraic_stage R rb).algHom ρ
      rwa [hρ, map_one, one_mul, hrb'] at this
    have hbalg : IsAlgebraic C (Ideal.Quotient.mk q db) :=
      (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom C (D ⧸ q) (FractionRing (D ⧸ q)))
        (IsFractionRing.injective _ _)).mp halg
    obtain ⟨c, hc0, e, he⟩ := hbalg.exists_nonzero_dvd hb
    refine ⟨a * e, c, hc0, ?_⟩
    have hb0 : algebraMap (D ⧸ q) (FractionRing (D ⧸ q)) (Ideal.Quotient.mk q db) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    rw [IsScalarTower.algebraMap_apply C (D ⧸ q) (FractionRing (D ⧸ q)), he, map_mul, map_mul,
      div_mul_eq_mul_div, mul_comm (algebraMap _ _ (Ideal.Quotient.mk q db)), ← mul_assoc,
      mul_div_assoc, div_self hb0, mul_one]

  have key : ∀ x : FractionRing (D ⧸ q), IsIntegral (D ⧸ q) x → x ∈ N := by
    intro x hx
    obtain ⟨a, c, hc0, hac⟩ := step1 x
    obtain ⟨P, hPm, hP⟩ := hx
    obtain ⟨da, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨Q, hQ, -, hQm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
      (Polynomial.map_surjective _ Ideal.Quotient.mk_surjective P) hPm
    obtain ⟨R, _, _, _, f, hf⟩ := hD (insert da Q.coeffs)
    obtain ⟨ra, hra⟩ := hf da (Finset.mem_insert_self _ _)
    have hQl : Q ∈ Polynomial.lifts f.toRingHom := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      by_cases hn : Q.coeff n = 0
      · exact ⟨0, by rw [hn, map_zero]⟩
      · obtain ⟨r, hr⟩ := hf _ (Finset.mem_insert_of_mem (Polynomial.coeff_mem_coeffs hn))
        exact ⟨r, hr⟩
    obtain ⟨QR, hQR, -, hQRm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hQl hQm
    obtain ⟨ρ, hρ⟩ := stage R f
    let E := FractionRing C ⊗[C] R
    obtain ⟨hart, hred⟩ := artinian_reduced_stage (C := C) R
    let ι : R →+* E := (Algebra.TensorProduct.includeRight : R →ₐ[C] E).toRingHom
    let ξ : E := (algebraMap C (FractionRing C) c)⁻¹ ⊗ₜ ra
    have hc' : algebraMap C (FractionRing (D ⧸ q)) c ≠ 0 := (map_ne_zero_iff _ hinj).mpr hc0
    have hra' : f ra = da := hra
    have hρξ : ρ ξ = x := by
      rw [hρ, hra', map_inv₀, hκ, ← hac, mul_comm, mul_inv_cancel_right₀ hc']
    have hρι : ∀ r : R, ρ (ι r) = algebraMap (D ⧸ q) (FractionRing (D ⧸ q))
        (Ideal.Quotient.mk q (f r)) := fun r ↦ by
      change ρ (1 ⊗ₜ r) = _; rw [hρ, map_one, one_mul]
    have hPξ : ρ (QR.eval₂ ι ξ) = 0 := by
      rw [show (ρ : E → FractionRing (D ⧸ q)) = ρ.toRingHom from rfl, Polynomial.hom_eval₂,
        show ρ.toRingHom ξ = x from hρξ]
      have : ρ.toRingHom.comp ι = (algebraMap (D ⧸ q) (FractionRing (D ⧸ q))).comp
          ((Ideal.Quotient.mk q).comp f.toRingHom) := RingHom.ext hρι
      rw [this, ← Polynomial.eval₂_map, ← Polynomial.map_map, hQR, hQ]
      exact hP

    let m : Ideal E := RingHom.ker ρ.toRingHom
    haveI : m.IsPrime := RingHom.ker_isPrime _
    have hmax : m.IsMaximal := Ideal.IsPrime.isMaximal' inferInstance
    let I₀ : MaximalSpectrum E := ⟨m, hmax⟩
    let Φ := IsArtinianRing.equivPi E
    let ε : E := Φ.symm (Pi.single I₀ 1)
    have hΦ : ∀ (y : E) (I : MaximalSpectrum E), Φ y I = Ideal.Quotient.mk I.asIdeal y :=
      fun _ _ ↦ rfl
    have hε : ∀ I, Ideal.Quotient.mk I.asIdeal ε = if I = I₀ then 1 else 0 := by
      intro I
      rw [← hΦ, AlgEquiv.apply_symm_apply]
      by_cases h : I = I₀
      · subst h; simp
      · simp [h]
    let η : E := ε * ξ
    have hρε : ρ ε = 1 := by
      have h1 := hε I₀
      rw [if_pos rfl, ← map_one (Ideal.Quotient.mk I₀.asIdeal), Ideal.Quotient.eq] at h1
      have h2 : ρ.toRingHom (ε - 1) = 0 := h1
      rw [map_sub, map_one, sub_eq_zero] at h2
      exact h2
    have hη : (Polynomial.X * QR).eval₂ ι η = 0 := by
      apply Φ.injective
      rw [map_zero]
      funext I
      rw [hΦ, Pi.zero_apply, Polynomial.eval₂_mul, Polynomial.eval₂_X, map_mul,
        show (Ideal.Quotient.mk I.asIdeal) (QR.eval₂ ι η) =
          QR.eval₂ ((Ideal.Quotient.mk I.asIdeal).comp ι) (Ideal.Quotient.mk I.asIdeal η) from
          Polynomial.hom_eval₂ _ _ _ _]
      by_cases h : I = I₀
      · subst h
        have : Ideal.Quotient.mk I₀.asIdeal η = Ideal.Quotient.mk I₀.asIdeal ξ := by
          rw [map_mul, hε, if_pos rfl, one_mul]
        rw [this, ← Polynomial.hom_eval₂,
          Ideal.Quotient.eq_zero_iff_mem.mpr (show QR.eval₂ ι ξ ∈ m from hPξ), mul_zero]
      · rw [map_mul, hε, if_neg h, zero_mul, zero_mul]

    let γ := Algebra.TensorProduct.comm C (FractionRing C) R
    have hγι : (γ.toRingHom).comp ι = algebraMap R (R ⊗[C] FractionRing C) := by
      ext r; simp [ι, γ, Algebra.TensorProduct.algebraMap_apply]
    have hint : IsIntegral R (γ η) := by
      refine ⟨Polynomial.X * QR, Polynomial.monic_X.mul hQRm, ?_⟩
      rw [← hγι]
      change Polynomial.eval₂ (γ.toRingEquiv.toRingHom.comp ι) (γ.toRingEquiv.toRingHom η) _ = 0
      rw [← Polynomial.hom_eval₂, hη, map_zero]
    obtain ⟨z, hz⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth (R := C) (S := R)
      (B := FractionRing C)).2 ⟨γ η, hint⟩
    have hx' : x = (ρ.comp γ.symm.toAlgHom) (γ η) := by
      change x = ρ (γ.symm (γ η))
      rw [AlgEquiv.symm_apply_apply, map_mul, hρε, one_mul, hρξ]
    have hz' : ((TensorProduct.toIntegralClosure C R (FractionRing C) z :
        integralClosure R (R ⊗[C] FractionRing C)) : R ⊗[C] FractionRing C) = γ η :=
      congrArg Subtype.val hz
    rw [hx', ← hz']
    clear hz hz' hx'
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z₁ z₂ h₁ h₂ => simpa using N.add_mem h₁ h₂
    | tmul r y =>
      have : ((TensorProduct.toIntegralClosure C R (FractionRing C) (r ⊗ₜ y) :
          integralClosure R (R ⊗[C] FractionRing C)) : R ⊗[C] FractionRing C) =
            r ⊗ₜ (y : FractionRing C) := rfl
      rw [this]
      change ρ (γ.symm (r ⊗ₜ (y : FractionRing C))) ∈ N
      rw [Algebra.TensorProduct.comm_symm_tmul, hρ, mul_comm, ← Algebra.smul_def]
      exact N.smul_mem _ (hκN y)

  haveI : IsNoetherian (D ⧸ q) N := isNoetherian_of_fg_of_noetherian N hNfg
  let ιN : integralClosure (D ⧸ q) (FractionRing (D ⧸ q)) →ₗ[D ⧸ q] N :=
    { toFun y := ⟨y, key y y.2⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  refine Module.Finite.of_injective ιN (fun y₁ y₂ h ↦ ?_)
  have h' := congrArg Subtype.val h
  exact Subtype.ext h'

attribute [instance] IndEtaleQuot.ringC IndEtaleQuot.domC IndEtaleQuot.ringD IndEtaleQuot.algD
  IndEtaleQuot.noeth IndEtaleQuot.prime

end WeilConjectures.PoincareDuality.Normalization
end

end
