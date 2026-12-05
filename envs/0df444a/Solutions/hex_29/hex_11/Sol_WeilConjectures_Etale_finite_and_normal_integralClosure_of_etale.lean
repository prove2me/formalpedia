-- Prove2me | solution 1 for WeilConjectures.Etale.finite_and_normal_integralClosure_of_etale
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:49:07.641397+00:00
-- url     : https://prove2.me/submissions/52e5bf99-a7d5-4152-b11c-3bcc074fd14d

import Mathlib
import Theorems.hex_a6.hex_11.Thm_WeilConjectures_Etale_exists_eq_of_isIntegral_localization
import Theorems.hex_81.hex_38.Thm_WeilConjectures_Etale_isField_of_isArtinianRing_of_isReduced_of_idempotent
import Theorems.hex_dd.hex_0c.Thm_WeilConjectures_Etale_isLocalization_integralClosure_of_isIntegral
import Theorems.hex_e8.hex_60.Thm_HopfOrder_integralClosure_finite_of_etale

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.finite_and_normal_integralClosure_of_etale`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

namespace WeilConjectures.Etale

/-- The integral closure in an étale algebra over the fraction field is finite and normal -/
theorem _root_.solution
    {R : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    {F : Type*} [CommRing F] [Algebra K F] [Algebra R F] [IsScalarTower R K F]
    [Algebra.Etale K F] :
    Module.Finite R (integralClosure R F) ∧
      ∀ (Q : Ideal (integralClosure R F)) [Q.IsPrime],
        IsDomain (Localization.AtPrime Q) ∧ IsIntegrallyClosed (Localization.AtPrime Q) := by
  refine ⟨HopfOrder.integralClosure_finite_of_etale (K := K), fun Q hQ => ?_⟩
  have hFK : Module.Finite K F := Algebra.FormallyUnramified.finite_of_free K F
  have hred : IsReduced F := Algebra.FormallyUnramified.isReduced_of_field K F
  have hart : IsArtinianRing F := IsArtinianRing.of_finite K F
  let B := integralClosure R F
  haveI : Q.IsPrime := hQ
  let FQ := Localization (Algebra.algebraMapSubmonoid F Q.primeCompl)
  haveI : IsScalarTower B (Localization.AtPrime Q) FQ :=
    isScalarTower_localizationAlgebra (Rₘ := Localization.AtPrime Q) (Sₘ := FQ) Q.primeCompl F

  have hB : ∀ f : F, IsIntegral B f → ∃ b : B, algebraMap B F b = f := fun f hf =>
    ⟨⟨f, isIntegral_trans (R := R) (A := B) f hf⟩, rfl⟩
  have hint : ∀ x : FQ, IsIntegral (Localization.AtPrime Q) x →
      ∃ y : Localization.AtPrime Q, algebraMap _ FQ y = x :=
    exists_eq_of_isIntegral_localization Q.primeCompl hB
  have hinj : Function.Injective (algebraMap (Localization.AtPrime Q) FQ) :=
    localizationAlgebra_injective (M := Q.primeCompl) (S := F) (Localization.AtPrime Q) FQ
      Subtype.val_injective
  have hBQ : Nontrivial (Localization.AtPrime Q) := inferInstance
  have hFQnt : Nontrivial FQ := hinj.nontrivial
  have hFQ : IsField FQ := by
    refine isField_of_isArtinianRing_of_isReduced_of_idempotent fun e he => ?_
    obtain ⟨y, rfl⟩ := hint e ⟨Polynomial.X ^ 2 - Polynomial.X,
      (Polynomial.monic_X_pow_sub (by simp)), by simp [he.eq, sq]⟩
    have hy : IsIdempotentElem y := hinj (by rw [map_mul]; exact he)
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self y with h | h
    · right; rw [h.mul_left_cancel (hy.eq.trans (mul_one y).symm), map_one]
    · left
      have := h.mul_left_cancel ((hy.one_sub).eq.trans (mul_one (1 - y)).symm)
      rw [show y = 0 by linear_combination -this, map_zero]
  let _ : Field FQ := hFQ.toField
  have hdom : IsDomain (Localization.AtPrime Q) := hinj.isDomain _
  refine ⟨hdom, ?_⟩

  have hloc := isLocalization_integralClosure_of_isIntegral (R := R) (Rₘ := K) (D := F)
    (nonZeroDivisors R)
  have hfrac : IsFractionRing (Localization.AtPrime Q) FQ := by
    refine ⟨fun y => ?_, fun z => ?_, fun {a b} h => ⟨1, by simpa using hinj h⟩⟩
    · have hy0 : (y : Localization.AtPrime Q) ≠ 0 := nonZeroDivisors.coe_ne_zero y
      exact (IsUnit.mk0 _ fun h0 => hy0 (hinj (h0.trans (map_zero _).symm)))
    · obtain ⟨⟨f, ⟨_, t0, ht0, rfl⟩⟩, hft⟩ :=
        IsLocalization.surj (Algebra.algebraMapSubmonoid F Q.primeCompl) z
      obtain ⟨⟨b, ⟨_, r, hr, rfl⟩⟩, hfb⟩ :=
        IsLocalization.surj (Algebra.algebraMapSubmonoid B (nonZeroDivisors R)) f
      simp only at hft hfb
      set d : Localization.AtPrime Q := algebraMap B _ (t0 * algebraMap R B r)
      have hd_eq : algebraMap (Localization.AtPrime Q) FQ d =
          algebraMap B FQ t0 * algebraMap B FQ (algebraMap R B r) := by
        show algebraMap (Localization.AtPrime Q) FQ
          (algebraMap B (Localization.AtPrime Q) (t0 * algebraMap R B r)) = _
        rw [map_mul, map_mul, ← IsScalarTower.algebraMap_apply,
          ← IsScalarTower.algebraMap_apply]
      have hdu : IsUnit (algebraMap (Localization.AtPrime Q) FQ d) := by
        rw [hd_eq]
        refine IsUnit.mul ?_ ?_
        · rw [IsScalarTower.algebraMap_apply B (Localization.AtPrime Q) FQ]
          exact (IsLocalization.map_units (Localization.AtPrime Q) ⟨t0, ht0⟩).map _
        · rw [IsScalarTower.algebraMap_apply B F FQ]
          exact (IsLocalization.map_units F
            (⟨_, r, hr, rfl⟩ : Algebra.algebraMapSubmonoid B (nonZeroDivisors R))).map _
      have hd0 : d ≠ 0 := fun h0 => by rw [h0, map_zero] at hdu; exact not_isUnit_zero hdu
      refine ⟨⟨algebraMap B _ b, d, mem_nonZeroDivisors_of_ne_zero hd0⟩, ?_⟩
      show z * algebraMap (Localization.AtPrime Q) FQ d = _
      rw [hd_eq, ← IsScalarTower.algebraMap_apply B (Localization.AtPrime Q) FQ b,
        IsScalarTower.algebraMap_apply B F FQ t0,
        IsScalarTower.algebraMap_apply B F FQ (algebraMap R B r),
        IsScalarTower.algebraMap_apply B F FQ b, ← hfb, map_mul, ← hft]
      ring
  exact (isIntegrallyClosed_iff FQ).2 fun {x} hx => hint x hx

end WeilConjectures.Etale

end
