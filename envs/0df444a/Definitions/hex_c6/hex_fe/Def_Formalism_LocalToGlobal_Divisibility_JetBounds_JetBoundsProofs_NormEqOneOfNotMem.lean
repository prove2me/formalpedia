-- Prove2me | Definitions.hex_c6.hex_fe.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetBoundsProofs_NormEqOneOfNotMem
-- name    : Formalism_LocalToGlobal_Divisibility_JetBounds_JetBoundsProofs_NormEqOneOfNotMem
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T23:47:12.8581+00:00
-- url     : https://prove2.me/theorems/c6fef3d6-6158-53b3-bfb5-72b6a8d2ba62
-- title:
--   Norm Eq One Of Not Mem
-- statement:
--   Definitions and structural lemmas for Norm Eq One Of Not Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/JetBounds/JetBoundsProofs/NormEqOneOfNotMem.lean

import Definitions.hex_82.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_EmbExists
import Definitions.hex_8f.hex_d2.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetBoundsProofs_NormInvNatCastLeOfDvd
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_4e.hex_f0.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_VwEqZeroOfNotMem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply


set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped BigOperators
noncomputable section
namespace Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.DworkPowerSeriesWeights
namespace EmbeddingLemmas
theorem norm_le_one_of_isIntegral {k : Type} [NormedField k] [IsUltrametricDist k] {y : k}
    (hy : IsIntegral ℤ y) : ‖y‖ ≤ 1 := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨p, hmon, hev⟩ := hy
  have hsumle : ∀ (s : Finset ℕ) (f : ℕ → k) (C : ℝ), 0 ≤ C → (∀ i ∈ s, ‖f i‖ ≤ C) → ‖∑ i ∈ s, f i‖ ≤ C := by
    intro s f C hC
    induction s using Finset.induction_on with
    | empty => intro _; simpa using hC
    | insert a s ha ih =>
      intro h
      rw [Finset.sum_insert ha]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))
  rw [hmon.as_sum, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finset_sum] at hev
  have hyn := eq_neg_of_add_eq_zero_left hev
  have hy1 : (1 : ℝ) ≤ ‖y‖ := hlt.le
  by_cases hn : p.natDegree = 0
  · rw [hn, pow_zero, Finset.range_zero, Finset.sum_empty, neg_zero] at hyn
    exact one_ne_zero hyn
  have hb : ∀ i ∈ Finset.range p.natDegree,
      ‖Polynomial.eval₂ (algebraMap ℤ k) y (Polynomial.C (p.coeff i) * Polynomial.X ^ i)‖ ≤ ‖y‖ ^ (p.natDegree - 1) := by
    intro i hi
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, norm_mul, norm_pow]
    have hc : ‖(algebraMap ℤ k) (p.coeff i)‖ ≤ 1 := by
      rw [algebraMap_int_eq, eq_intCast]
      exact IsUltrametricDist.norm_intCast_le_one k _
    have hi' : i ≤ p.natDegree - 1 := by
      have := Finset.mem_range.1 hi
      omega
    calc ‖(algebraMap ℤ k) (p.coeff i)‖ * ‖y‖ ^ i ≤ 1 * ‖y‖ ^ (p.natDegree - 1) :=
          mul_le_mul hc (pow_le_pow_right₀ hy1 hi') (by positivity) zero_le_one
      _ = ‖y‖ ^ (p.natDegree - 1) := one_mul _
  have hle := hsumle _ _ _ (by positivity) hb
  have hle' : ‖y‖ ^ p.natDegree ≤ ‖y‖ ^ (p.natDegree - 1) := by
    rw [← norm_pow, hyn, norm_neg]
    exact hle
  have hlt' : ‖y‖ ^ (p.natDegree - 1) < ‖y‖ ^ p.natDegree := pow_lt_pow_right₀ hlt (by omega)
  linarith [hle']
variable {K : Type} [Field K] [NumberField K] [StarRing K]
theorem cAdd (x y : 𝓞 K) : ((x + y : 𝓞 K) : K) = (x : K) + (y : K) := map_add (algebraMap (𝓞 K) K) x y
theorem cMul (x y : 𝓞 K) : ((x * y : 𝓞 K) : K) = (x : K) * (y : K) := map_mul (algebraMap (𝓞 K) K) x y
theorem cZero : ((0 : 𝓞 K) : K) = 0 := map_zero (algebraMap (𝓞 K) K)
variable {l : ℕ} [Fact l.Prime]
theorem norm_int_le (σ : K →+* ℂ_[l]) (x : 𝓞 K) : ‖σ (x : K)‖ ≤ 1 := by
  obtain ⟨p, hp, hpx⟩ := NumberField.RingOfIntegers.isIntegral_coe x
  refine norm_le_one_of_isIntegral ⟨p, hp, ?_⟩
  have h := congrArg σ hpx
  rw [map_zero, Polynomial.hom_eval₂] at h
  have h2 : Polynomial.eval₂ (Int.castRingHom ℂ_[l]) (σ x) p = 0 := by
    rw [← RingHom.ext_int (σ.comp (algebraMap ℤ K)) (Int.castRingHom ℂ_[l])]
    exact h
  exact h2
def normIdeal (σ : K →+* ℂ_[l]) : Ideal (𝓞 K) where
  carrier := {x | ‖σ (x : K)‖ < 1}
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [cAdd, map_add]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx hy)
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    rw [cZero, map_zero, norm_zero]
    exact one_pos
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [smul_eq_mul, cMul, map_mul, norm_mul]
    calc ‖σ (c : K)‖ * ‖σ (x : K)‖ ≤ 1 * ‖σ (x : K)‖ :=
          mul_le_mul_of_nonneg_right (norm_int_le σ c) (norm_nonneg _)
      _ < 1 := by rwa [one_mul]
end EmbeddingLemmas
end Formalism.L2.DIV


