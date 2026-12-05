-- Prove2me | solution 1 for WeilConjectures.Etale.genericInv_comp_fwd
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:09:41.185322+00:00
-- url     : https://prove2.me/submissions/dbd87722-b3d2-49be-b8a2-0d32b3f9024c

import Mathlib
import Definitions.hex_a7.hex_d6.Def_WeilConjectures_Etale_BijectiveGenericFwdDefsHeavy2
import Definitions.hex_6a.hex_15.Def_WeilConjectures_Etale_BijectiveGenericFwdDefsHeavy3
import Theorems.hex_2a.hex_fa.Thm_WeilConjectures_Etale_genericInvS_tmul
import Theorems.hex_1e.hex_d9.Thm_WeilConjectures_Etale_tensorToBaseChange_tmul

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.genericInv_comp_fwd`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open Polynomial TensorProduct

namespace WeilConjectures.Etale

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  (π : A) (πB : B) (e d : ℕ) (w : Bˣ) (hw : algebraMap A B π = w * πB ^ e)

local notation "O₁" => AdjoinRoot (X ^ (e * d) - C π)
local notation "R₁" => B ⊗[A] O₁

private lemma root_pow_eq'' {R : Type*} [CommRing R] (n : ℕ) (c : R) :
    AdjoinRoot.root (X ^ n - C c) ^ n = AdjoinRoot.of _ c := by
  have := AdjoinRoot.eval₂_root (X ^ n - C c)
  simpa [sub_eq_zero] using this

private lemma pow_mul_inv_unit {T : Type*} [CommRing T] (n : ℕ) (Y G P : T) (hP : IsUnit P)
    (h : Y ^ n = G * P ^ n) : (Y * ((hP.unit⁻¹ : Tˣ) : T)) ^ n = G := by
  have hu : P * ((hP.unit⁻¹ : Tˣ) : T) = 1 := by
    have := hP.unit.mul_inv
    rwa [hP.unit_spec] at this
  rw [mul_pow, h, mul_assoc, ← mul_pow, hu, one_pow, mul_one]

private lemma genericInvB'_of (hπB : IsUnit (algebraMap R₁ (Localization.Away (algebraMap A R₁ π))
      ((algebraMap B R₁) πB))) (b : B) :
    genericInvB' π πB e d w hw hπB (AdjoinRoot.of _ b) =
      algebraMap R₁ (Localization.Away (algebraMap A R₁ π)) (algebraMap B R₁ b) := by
  simp only [genericInvB', AdjoinRoot.lift_of, RingHom.comp_apply]

/-- `genericInv` is a left inverse of `genericFwd` -/
theorem _root_.solution (hπB : IsUnit (algebraMap R₁ (Localization.Away (algebraMap A R₁ π))
      ((algebraMap B R₁) πB))) :
    (genericInv π πB e d w hw hπB).comp (genericFwd π πB e d w hw) = RingHom.id _ := by
  let _ := (adjoinRootPowMap π e d).toAlgebra
  let _ := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
  apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap A R₁ π))
  refine RingHom.ext fun r => ?_
  induction r using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b o =>
    simp only [RingHom.comp_apply, RingHom.id_apply, genericFwd, IsLocalization.map_eq,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, genericInv, IsLocalization.Away.lift,
      IsLocalization.lift_eq]
    rw [tensorToBaseChange_tmul, genericInvS_tmul, genericInvB'_of]
    show algebraMap R₁ (Localization.Away (algebraMap A R₁ π))
        (Algebra.TensorProduct.includeRight (R := A) (A := B) o) *
      algebraMap R₁ (Localization.Away (algebraMap A R₁ π)) (b ⊗ₜ[A] (1 : O₁)) = _
    rw [← map_mul, Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one]
  | add x y hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]

end WeilConjectures.Etale

end
