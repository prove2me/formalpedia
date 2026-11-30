-- Prove2me | solution 1 for Nikodym.LowerBound.aeval_injective_of_pow_idealOfVars_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:07:21.172687+00:00
-- url     : https://prove2.me/submissions/68201f48-8e3c-4521-9c1f-ca387ab0c485

import Definitions.hex_a1.hex_d5.Def_Nikodym_LowerBound_Algebra_DimensionExtra
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Theorems.hex_7c.hex_7b.Thm_P2M_Nikodym_LowerBound_finite_of_pow_idealOfVars_le__3b0dc52104ee
import Theorems.hex_c4.hex_33.Thm_Nikodym_LowerBound_coe_quotDim
import Theorems.hex_52.hex_1a.Thm_Nikodym_LowerBound_ringKrullDim_eq_of_isIntegral
import Theorems.hex_f6.hex_cb.Thm_Nikodym_LowerBound_ringKrullDim_mvPolynomial_fin_eq


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Ideal
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n : ℕ}
set_option synthInstance.maxHeartbeats 80000
namespace Nikodym.LowerBound
theorem _root_.solution {J : Ideal (MvPolynomial (Fin n) K)} (hJ : J ≠ ⊤)
    (hJh : J.IsHomogeneous (homogeneousSubmodule (Fin n) K)) {s : ℕ} (hs : s ≤ quotDim J)
    {y : Fin s → MvPolynomial (Fin n) K} (hy : ∀ i, (y i).IsHomogeneous 1) {N : ℕ}
    (hN : idealOfVars (Fin n) K ^ N ≤ J ⊔ Ideal.span (Set.range y)) :
    Function.Injective (MvPolynomial.aeval (fun i ↦ Ideal.Quotient.mk J (y i)) :
      MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin n) K ⧸ J) := by
  set g : MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin n) K ⧸ J :=
    MvPolynomial.aeval fun i ↦ Ideal.Quotient.mk J (y i) with hg
  letI : Algebra (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) := g.toRingHom.toAlgebra
  haveI : Module.Finite (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) :=
    finite_of_pow_idealOfVars_le' hJh hy hN (RingHom.algebraMap_toAlgebra _)
  haveI : Algebra.IsIntegral (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) :=
    Algebra.IsIntegral.of_finite _ _
  set ker := RingHom.ker g.toRingHom with hker
  suffices hbot : ker = ⊥ from
    (RingHom.injective_iff_ker_eq_bot g.toRingHom).mpr hbot
  by_contra hne
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  -- the image `T := S ⧸ ker` and the integral injective map `T → Q ⧸ J`
  letI : Algebra (MvPolynomial (Fin s) K ⧸ ker) (MvPolynomial (Fin n) K ⧸ J) :=
    (RingHom.kerLift g.toRingHom).toAlgebra
  haveI : IsScalarTower (MvPolynomial (Fin s) K) (MvPolynomial (Fin s) K ⧸ ker)
      (MvPolynomial (Fin n) K ⧸ J) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (RingHom.kerLift_mk g.toRingHom x).symm
  haveI : Algebra.IsIntegral (MvPolynomial (Fin s) K ⧸ ker) (MvPolynomial (Fin n) K ⧸ J) :=
    ⟨fun x ↦ (Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin s) K) x).tower_top⟩
  haveI : FaithfulSMul (MvPolynomial (Fin s) K ⧸ ker) (MvPolynomial (Fin n) K ⧸ J) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.kerLift_injective _)
  have h1 : ringKrullDim (MvPolynomial (Fin n) K ⧸ J) =
      ringKrullDim (MvPolynomial (Fin s) K ⧸ ker) :=
    ringKrullDim_eq_of_isIntegral
  have h2 : ringKrullDim (MvPolynomial (Fin s) K ⧸ ker) ≤
      ringKrullDim (MvPolynomial (Fin s) K ⧸ Ideal.span {r}) :=
    ringKrullDim_le_of_surjective
      (Ideal.Quotient.factor ((Ideal.span_singleton_le_iff_mem _).mpr hr))
      (Ideal.Quotient.factor_surjective _)
  have h3 : ringKrullDim (MvPolynomial (Fin s) K ⧸ Ideal.span {r}) + 1 ≤
      ringKrullDim (MvPolynomial (Fin s) K) :=
    ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hr0)
  rw [ringKrullDim_mvPolynomial_fin_eq] at h3
  rw [← coe_quotDim J hJ] at h1
  have h4 : (quotDim J : WithBot ℕ∞) + 1 ≤ (s : WithBot ℕ∞) := by
    calc (quotDim J : WithBot ℕ∞) + 1 = ringKrullDim (MvPolynomial (Fin s) K ⧸ ker) + 1 := by
          rw [h1]
      _ ≤ ringKrullDim (MvPolynomial (Fin s) K ⧸ Ideal.span {r}) + 1 := by gcongr
      _ ≤ s := h3
  have h5 : quotDim J + 1 ≤ s := by exact_mod_cast h4
  omega
end Nikodym.LowerBound
