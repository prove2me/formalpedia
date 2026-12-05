-- Prove2me | solution 1 for WeilConjectures.Etale.exists_smul_mem_range_of_unique
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T18:52:04.628253+00:00
-- url     : https://prove2.me/submissions/9302e7c4-6278-4719-85de-ec4a51c0d9ef

import Mathlib
import Definitions.hex_07.hex_b1.Def_WeilConjectures_Etale_FiniteEtaleRankOne

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_smul_mem_range_of_unique`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open TensorProduct

namespace WeilConjectures.Etale

universe u

variable {B T : Type u} [CommRing B] [CommRing T] [Algebra B T] [Module.Finite B T]
  [Algebra.Etale B T] (r : Ideal B) [r.IsPrime] (R : Ideal T) [R.IsPrime] [R.LiesOver r]

set_option backward.isDefEq.respectTransparency false in

/-- A unique prime with trivial residue extension is reached after inverting one element -/
theorem _root_.solution
    (hR : ∀ R' : Ideal T, R'.IsPrime → R'.LiesOver r → R' = R)
    (hκ : Function.Bijective (Ideal.ResidueField.mapₐ r R (Algebra.ofId B T) (R.over_def r))) :
    ∃ b ∉ r, ∀ t : T, ∃ β : B, b • t = algebraMap B T β := by
  obtain ⟨b₁, hb₁, h₁⟩ := exists_smul_tmul_sub_eq_zero r R hR hκ
  let κ := r.ResidueField
  let L := LinearMap.range (Algebra.linearMap B T)
  let N := T ⧸ L
  have h1L : (1 : T) ∈ L := ⟨1, by simp⟩
  have hb₁κ : algebraMap B κ b₁ ≠ 0 := by
    rwa [Ne, Ideal.algebraMap_residueField_eq_zero]

  have hsub : Subsingleton (κ ⊗[B] N) := by
    let π : κ ⊗[B] T →ₗ[κ] κ ⊗[B] N := L.mkQ.baseChange κ
    have hπ : Function.Surjective π := LinearMap.lTensor_surjective _ L.mkQ_surjective
    by_cases hF : Subsingleton (κ ⊗[B] T)
    · exact hπ.subsingleton
    rw [not_subsingleton_iff_nontrivial] at hF
    obtain ⟨φ, hφ⟩ : ∃ φ : κ ⊗[B] T →ₗ[κ] κ, φ 1 = 1 := by
      obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero κ (one_ne_zero (α := κ ⊗[B] T))
      exact ⟨(f 1)⁻¹ • f, by simp [inv_mul_cancel₀ hf]⟩
    let Ψ : T ⊗[B] T →ₗ[B] κ ⊗[B] T := TensorProduct.lift
      (LinearMap.mk₂ B (fun t₁ t₂ ↦ φ ((1 : κ) ⊗ₜ[B] t₂) • ((1 : κ) ⊗ₜ[B] t₁))
        (fun _ _ _ ↦ by simp [tmul_add, smul_add])
        (fun c _ _ ↦ by simp [tmul_smul, smul_comm c])
        (fun _ _ _ ↦ by simp [tmul_add, add_smul])
        (fun c _ _ ↦ by
          rw [tmul_smul, ← algebraMap_smul κ c ((1 : κ) ⊗ₜ[B] _), φ.map_smul, smul_assoc,
            algebraMap_smul]))
    have key : ∀ t : T, (1 : κ) ⊗ₜ[B] t = φ ((1 : κ) ⊗ₜ[B] t) • (1 : κ ⊗[B] T) := by
      intro t
      have h := congrArg Ψ (h₁ t)
      simp only [map_smul, map_sub, map_zero, Ψ, lift.tmul, LinearMap.mk₂_apply] at h
      change b₁ • (φ ((1 : κ) ⊗ₜ[B] t) • ((1 : κ) ⊗ₜ[B] (1 : T)) -
        φ ((1 : κ) ⊗ₜ[B] (1 : T)) • ((1 : κ) ⊗ₜ[B] t)) = 0 at h
      rw [show ((1 : κ) ⊗ₜ[B] (1 : T)) = (1 : κ ⊗[B] T) from rfl, hφ, one_smul,
        ← algebraMap_smul κ b₁, smul_eq_zero, sub_eq_zero] at h
      exact (h.resolve_left hb₁κ).symm
    refine ⟨fun x y ↦ ?_⟩
    suffices ∀ z : κ ⊗[B] N, z = 0 by rw [this x, this y]
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | add z₁ z₂ h₁ h₂ => rw [h₁, h₂, add_zero]
    | tmul c n =>
      obtain ⟨t, rfl⟩ := L.mkQ_surjective n
      have : (c ⊗ₜ[B] L.mkQ t : κ ⊗[B] N) = c • π ((1 : κ) ⊗ₜ[B] t) := by
        rw [LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this, key t, map_smul, show (1 : κ ⊗[B] T) = (1 : κ) ⊗ₜ[B] (1 : T) from rfl]
      have h0 : L.mkQ (1 : T) = 0 := (Submodule.Quotient.mk_eq_zero L).2 h1L
      have : π ((1 : κ) ⊗ₜ[B] (1 : T)) = 0 := by
        rw [LinearMap.baseChange_tmul, h0, tmul_zero]
      rw [this, smul_zero, smul_zero]

  have hns : (⟨r, inferInstance⟩ : PrimeSpectrum B) ∉ Module.support B N := by
    rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct, ← not_subsingleton_iff_nontrivial]
    exact not_not.2 hsub
  rw [Module.support_eq_zeroLocus, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe] at hns
  obtain ⟨b, hb, hbr⟩ := Set.not_subset.1 hns
  refine ⟨b, hbr, fun t ↦ ?_⟩
  have : b • L.mkQ t = 0 := Module.mem_annihilator.1 hb _
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
  obtain ⟨β, hβ⟩ := this
  exact ⟨β, hβ.symm⟩

end WeilConjectures.Etale

end
