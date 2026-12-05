-- Prove2me | Definitions.hex_a9.hex_2c.Def_WeilConjectures_HigherDirectImage_CurveExtAlg
-- name    : WeilConjectures_HigherDirectImage_CurveExtAlg
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:45.940866+00:00
-- url     : https://prove2.me/theorems/a92c4986-a841-5393-a895-e7507e16676d
-- title:
--   A smooth algebra over an integrally closed domain and its generic fibre
-- statement:
--   Let $R$ be an integrally closed domain with fraction field $K$ and $C$ a smooth $R$-algebra. Then $C\to C\otimes_RK$ is injective; every element of $C\otimes_RK$ becomes of the form $c\otimes1$ after multiplication by some nonzero $r\in R$; and an element of $C\otimes_RK$ integral over $C$ with $rx=c\otimes1$ gives, at each prime of $C$, an element $y$ of the localization with $ry=c$. These are steps towards the integral closedness of $C$ in its generic fibre.
-- source:
--   Auxiliary material of this formalization (commutative algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Theorems.hex_6d.hex_62.Thm_Algebra_Smooth_isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed_of_isLocalization_atPrime
import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A smooth algebra over an integrally closed domain and its generic fibre -/

noncomputable section

open scoped TensorProduct nonZeroDivisors

namespace WeilConjectures.HigherDirectImage.Curve

universe u

variable {R : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
  {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]
  {C : Type u} [CommRing C] [Algebra R C] [Algebra.Smooth R C]

omit [IsDomain R] [IsIntegrallyClosed R] in

theorem includeLeft_injective_of_smooth :
    Function.Injective (Algebra.TensorProduct.includeLeft : C →ₐ[R] C ⊗[R] K) :=
  Algebra.TensorProduct.includeLeft_injective (IsFractionRing.injective R K)

omit [IsIntegrallyClosed R] [Algebra.Smooth R C] in

theorem exists_mul_eq_includeLeft (x : C ⊗[R] K) :
    ∃ r ∈ R⁰, ∃ c : C, algebraMap R (C ⊗[R] K) r * x = c ⊗ₜ[R] (1 : K) := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨1, one_mem _, 0, by simp⟩
  | tmul c k =>
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) k
    refine ⟨b, hb, a • c, ?_⟩
    have : algebraMap R K b ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    rw [Algebra.TensorProduct.algebraMap_apply', Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      mul_div_cancel₀ _ this, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  | add x y hx hy =>
    obtain ⟨r, hr, c, hc⟩ := hx
    obtain ⟨s, hs, d, hd⟩ := hy
    refine ⟨r * s, mul_mem hr hs, s • c + r • d, ?_⟩
    rw [TensorProduct.add_tmul, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul',
      Algebra.smul_def, Algebra.smul_def, ← hc, ← hd, map_mul]
    ring

theorem exists_eq_mul_localization (𝔪 : Ideal C) [𝔪.IsPrime] {r : R} {c : C}
    {x : C ⊗[R] K} (hx : IsIntegral C x)
    (hcx : algebraMap R (C ⊗[R] K) r * x = c ⊗ₜ[R] (1 : K)) :
    ∃ y : Localization.AtPrime 𝔪,
      algebraMap C (Localization.AtPrime 𝔪) c = algebraMap R (Localization.AtPrime 𝔪) r * y := by
  set Cm := Localization.AtPrime 𝔪
  obtain ⟨hdom, hic⟩ :=
    Algebra.Smooth.isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed_of_isLocalization_atPrime
      R C 𝔪 Cm
  set L := FractionRing Cm

  have hRL : Function.Injective (algebraMap R L) := by
    have hflat : Module.Flat R Cm := Module.Flat.trans R C Cm
    have hRC : Function.Injective (algebraMap R Cm) := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      by_contra h0
      have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := Cm)
        (mem_nonZeroDivisors_of_ne_zero h0)
      have : a • (1 : Cm) = a • (0 : Cm) := by rw [Algebra.smul_def, ha, zero_mul, smul_zero]
      exact one_ne_zero (hreg this)
    rw [IsScalarTower.algebraMap_eq R Cm L]
    exact (IsFractionRing.injective Cm L).comp hRC
  let κ : K →ₐ[R] L := IsFractionRing.liftAlgHom (g := Algebra.ofId R L) hRL
  let Φ : C ⊗[R] K →ₐ[C] L :=
    Algebra.TensorProduct.lift (Algebra.ofId C L) κ (fun _ _ => Commute.all _ _)
  have hΦx : IsIntegral Cm (Φ x) := (hx.map Φ).tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hΦx
  refine ⟨y, IsFractionRing.injective Cm L ?_⟩
  have h1 := congrArg Φ hcx
  rw [map_mul, IsScalarTower.algebraMap_apply R C (C ⊗[R] K), AlgHom.commutes] at h1
  have h2 : Φ (c ⊗ₜ[R] (1 : K)) = algebraMap C L c := by
    simp [Φ, Algebra.TensorProduct.lift_tmul]
  rw [map_mul, hy, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply R C L, h1, h2]

end WeilConjectures.HigherDirectImage.Curve


