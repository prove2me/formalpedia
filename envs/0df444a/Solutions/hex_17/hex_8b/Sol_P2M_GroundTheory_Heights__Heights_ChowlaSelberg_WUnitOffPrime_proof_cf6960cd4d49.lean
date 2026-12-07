-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowlaSelberg_WUnitOffPrime_proof_cf6960cd4d49
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:23:56.514537+00:00
-- url     : https://prove2.me/submissions/7e91b351-87be-45f4-89b7-b4e06c893016

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_08.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWUnitOffPrime
import Theorems.hex_2c.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_isTotallyComplex_of_primeDiscriminant_90e69def7ebc
import Theorems.hex_fd.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_discrRatio_spanSingleton_810d71bed047
import Theorems.hex_89.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_isIntegral_discrRatio_e398a37169da
import Theorems.hex_95.hex_62.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_exists_discrRatio_pow_75ab17bf6f0f
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField NumberField.InfinitePlace Module GroundTheory.Global GroundTheory.Global.Elliptic FractionalIdeal
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K]
variable (σ : K →+* ℂ)
variable (hK : finrank ℚ K = 2) [IsTotallyComplex K]
include hK
variable [Algebra.IsQuadraticExtension ℚ K] (S : PrimeDiscriminant K)
omit hK [IsTotallyComplex K]
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg
namespace WUnitOffPrime
theorem _root_.solution (hW : WCocycle.Statement S) (hΔ : DeltaRatioIntegral.Statement)
    (hj : JIntegral.Statement S) : WUnitOffPrime.Statement S := by
  intro σ L hL 𝔭 h𝔭 hp
  have := isTotallyComplex_of_primeDiscriminant S
  have hK : finrank ℚ K = 2 := Algebra.IsQuadraticExtension.finrank_eq_two ℚ K

  obtain ⟨n, π, hπ0, hπ⟩ : ∃ (n : ℕ) (π : 𝓞 K), π ≠ 0 ∧
      (𝔭 : Ideal (𝓞 K)) ^ (n + 1) = Ideal.span {π} := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos (ClassGroup.mk0 𝔭)).ne'
    have h1 : ClassGroup.mk0 (𝔭 ^ (n + 1)) = 1 := by
      rw [map_pow, show n + 1 = orderOf (ClassGroup.mk0 𝔭) from hn.symm, pow_orderOf_eq_one]
    have hpr := (ClassGroup.mk0_eq_one_iff (𝔭 ^ (n + 1)).2).1 h1
    rw [SubmonoidClass.coe_pow] at hpr
    refine ⟨n, Submodule.IsPrincipal.generator _, ?_, (Ideal.span_singleton_generator _).symm⟩
    intro h0
    have hb : (𝔭 : Ideal (𝓞 K)) ^ (n + 1) = ⊥ := by
      rw [← Ideal.span_singleton_generator ((𝔭 : Ideal (𝓞 K)) ^ (n + 1)), h0,
        Ideal.span_singleton_eq_bot]
    exact nonZeroDivisors.coe_ne_zero (𝔭 ^ (n + 1)) (by rw [SubmonoidClass.coe_pow, hb]; rfl)
  have hπK : algebraMap (𝓞 K) K π ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)).2 hπ0
  have hU : ((FractionalIdeal.mk0 K 𝔭 ^ (n + 1) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
      FractionalIdeal (𝓞 K)⁰ K) = spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K π) := by
    rw [Units.val_pow_eq_pow_val, FractionalIdeal.coe_mk0, ← coeIdeal_pow, hπ,
      coeIdeal_span_singleton]
  obtain ⟨c, hc, e⟩ := exists_discrRatio_pow σ hK S hW hΔ hj L hL 𝔭 hp n
  rw [discrRatio_spanSingleton σ hK L hL _ hπK _ hU] at e
  have hwint := isIntegral_discrRatio σ hK hΔ (hj σ) L hL 𝔭 hp
  refine ⟨(hwint.tower_top (A := ℚ)).isAlgebraic, ?_⟩
  rintro F _ _ ι τ hτ ⟨x, hx⟩
  have hcomp : ∀ z : K, τ (ι z) = σ z := fun z ↦ by rw [← hτ]; rfl
  have hσπ : σ (algebraMap (𝓞 K) K π) ≠ 0 := (map_ne_zero σ).2 hπK
  have hw0 : discrRatio σ L.lattice (FractionalIdeal.mk0 K 𝔭) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at e
    exact pow_ne_zero 12 hσπ e
  have hxint : IsIntegral ℤ x := by
    rw [← isIntegral_algHom_iff τ.toIntAlgHom τ.injective]
    change IsIntegral ℤ (τ x)
    rw [hx]
    exact hwint
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hw0 (by rw [← hx, map_zero])
  set y : F := ι (algebraMap (𝓞 K) K π) ^ 12 / x with hy_def
  have hy : τ y = c := by
    rw [hy_def, map_div₀, map_pow, hcomp, hx, e, mul_div_cancel_left₀ _ hw0]
  have hyint : IsIntegral ℤ y := by
    rw [← isIntegral_algHom_iff τ.toIntAlgHom τ.injective]
    change IsIntegral ℤ (τ y)
    rw [hy]
    exact hc
  refine ⟨⟨x, hxint⟩, hx, fun Q hQ hnot hxQ ↦ hnot ?_⟩
  have hxy : (⟨x, hxint⟩ : 𝓞 F) * ⟨y, hyint⟩ = RingOfIntegers.mapRingHom ι π ^ 12 := by
    ext
    change x * y = algebraMap (𝓞 F) F (RingOfIntegers.mapRingHom ι π ^ 12)
    rw [hy_def, mul_div_cancel₀ _ hx0, map_pow]
    rfl
  have hπQ : RingOfIntegers.mapRingHom ι π ∈ Q :=
    hQ.isPrime.mem_of_pow_mem 12 (hxy ▸ Q.mul_mem_right _ hxQ)
  have hle : Ideal.map (RingOfIntegers.mapRingHom ι) ((𝔭 : Ideal (𝓞 K)) ^ (n + 1)) ≤ Q := by
    rw [hπ, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
    exact hπQ
  rw [Ideal.map_pow] at hle
  have := hQ.isPrime
  exact Ideal.IsPrime.le_of_pow_le hle
end WUnitOffPrime
end GroundTheory.Heights₂.Heights.ChowlaSelberg
