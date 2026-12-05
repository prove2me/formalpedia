-- Prove2me | solution 1 for WeilConjectures.Etale.genericFwd_comp_invB_prime
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:30:04.809473+00:00
-- url     : https://prove2.me/submissions/9662a4ea-a60f-493e-af13-e6dc359f128c

import Mathlib
import Theorems.hex_fb.hex_50.Thm_WeilConjectures_Etale_genericFwd_algebraMap
import Theorems.hex_99.hex_7c.Thm_WeilConjectures_Etale_tensorToBaseChange_rootPow
import Theorems.hex_1e.hex_d9.Thm_WeilConjectures_Etale_tensorToBaseChange_tmul

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.genericFwd_comp_invB_prime`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open Polynomial TensorProduct

namespace WeilConjectures.Etale

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  (π : A) (πB : B) (e d : ℕ) (w : Bˣ) (hw : algebraMap A B π = w * πB ^ e)

local notation "A₁" => AdjoinRoot (X ^ e - C π)
local notation "O₁" => AdjoinRoot (X ^ (e * d) - C π)
local notation "B'" => AdjoinRoot (X ^ e - C (w : B))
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

private lemma mul_inv_cancel_of_eq {T : Type*} [CommRing T] (a b c z : T) (h : a = b * z)
    (hc : b * c = 1) : a * c = z := by
  rw [h, mul_comm b z, mul_assoc, hc, mul_one]
set_option maxHeartbeats 400000 in
/-- `genericFwd` after `genericInvB'` -/
theorem _root_.solution (hπB : IsUnit (algebraMap R₁ (Localization.Away (algebraMap A R₁ π))
      ((algebraMap B R₁) πB))) :
    letI := (adjoinRootPowMap π e d).toAlgebra
    letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
    (genericFwd π πB e d w hw).comp (genericInvB' π πB e d w hw hπB) =
      (algebraMap (O₁ ⊗[A₁] B') (Localization.Away (algebraMap A (O₁ ⊗[A₁] B') π))).comp
        (Algebra.TensorProduct.includeRight (R := A₁) (A := O₁) (B := B')).toRingHom := by
  let _ := (adjoinRootPowMap π e d).toAlgebra
  let _ := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
  set T₂ := Localization.Away (algebraMap A (O₁ ⊗[A₁] B') π)
  refine AdjoinRoot.ringHom_ext ?_ ?_
  · refine RingHom.ext fun b => ?_
    simp only [RingHom.comp_apply]
    rw [genericInvB'_of, genericFwd_algebraMap]
    show _ = algebraMap (O₁ ⊗[A₁] B') T₂ ((1 : O₁) ⊗ₜ AdjoinRoot.of _ b)
    congr 1
    exact (tensorToBaseChange_tmul π πB e d w hw b 1)
  · simp only [RingHom.comp_apply]
    simp only [genericInvB', AdjoinRoot.lift_root, map_mul]
    set U := hπB.unit
    have hU : genericFwd π πB e d w hw (U : Localization.Away (algebraMap A R₁ π)) =
        algebraMap (O₁ ⊗[A₁] B') T₂ ((1 : O₁) ⊗ₜ AdjoinRoot.of (X ^ e - C (w : B)) πB) := by
      rw [hπB.unit_spec, genericFwd_algebraMap]
      congr 1
      exact tensorToBaseChange_tmul π πB e d w hw πB 1
    have hUi : genericFwd π πB e d w hw (U : Localization.Away (algebraMap A R₁ π)) *
        genericFwd π πB e d w hw ((U⁻¹ : (Localization.Away (algebraMap A R₁ π))ˣ) :
          Localization.Away (algebraMap A R₁ π)) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hY : genericFwd π πB e d w hw (algebraMap R₁ (Localization.Away (algebraMap A R₁ π))
          (Algebra.TensorProduct.includeRight (R := A) (A := B)
            (AdjoinRoot.root (X ^ (e * d) - C π) ^ d))) =
        genericFwd π πB e d w hw (U : Localization.Away (algebraMap A R₁ π)) *
          algebraMap (O₁ ⊗[A₁] B') T₂ ((1 : O₁) ⊗ₜ AdjoinRoot.root (X ^ e - C (w : B))) := by
      refine (genericFwd_algebraMap π πB e d w hw _).trans ?_
      refine (congrArg (algebraMap (O₁ ⊗[A₁] B') T₂)
        (tensorToBaseChange_rootPow π πB e d w hw)).trans ?_
      refine ((algebraMap (O₁ ⊗[A₁] B') T₂).map_mul _ _).trans ?_
      exact congrArg (· * algebraMap (O₁ ⊗[A₁] B') T₂
        ((1 : O₁) ⊗ₜ AdjoinRoot.root (X ^ e - C (w : B)))) hU.symm
    exact mul_inv_cancel_of_eq _ _ _ _ hY hUi

end WeilConjectures.Etale

end
