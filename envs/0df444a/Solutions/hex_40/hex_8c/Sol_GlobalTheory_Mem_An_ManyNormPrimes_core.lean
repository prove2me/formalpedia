-- Prove2me | solution 1 for GlobalTheory.Mem.An.ManyNormPrimes.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:28:20.770314+00:00
-- url     : https://prove2.me/submissions/b940ad1f-2d10-4d18-a03c-fb2f5954cca9

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_a7.hex_8a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__QuadraticHeckeZeroEstimates_ea9382cec28607a3
import Definitions.hex_dc.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormPrimesShortIntervalLowerStatement
import Definitions.hex_8e.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormPrimesDyadicLowerBound
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_68.hex_89.Thm_GlobalTheory_Mem_RayNo_Rel_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.An GlobalTheory.Mem.An.ManyNormPrimes
namespace GlobalTheory.Mem.An.ManyNormPrimes
theorem _root_.solution (C₀ Cr cr c t B Y : ℝ) (hC₀ : 0 < C₀) (hCr : 0 < Cr) (hcr : 0 < cr) (hc : 0 < c)
    (ht : 10000 ≤ t) (htC : C₀ ≤ t) (h1 : Cr * Real.exp (-cr * t) ≤ 1 / 200)
    (h2 : 40 * Real.exp (-(1 / 20) * t) ≤ c) (hB : 1 < B) (hBt : Real.log B ≤ 8 * t ^ 2)
    (hY : 0 < Y) (hYt : 8 * t ^ 5 ≤ Real.log Y) :
    B ^ C₀ ≤ Y ∧ Formalism.HermitianLattices.GL2PrimeSums.rhoErr Cr cr B Y ≤ 1 / 100 ∧ B ^ (7 : ℝ) ≤ 1 * Y ^ ((1 : ℝ) / 3) ∧
      Y ^ ((9 : ℝ) / 10) ≤ c * 1 * B ^ (-6 : ℝ) * Y / Real.log Y := by
  have hB0 : 0 < B := by linarith
  have hlB : 0 < Real.log B := Real.log_pos hB
  set L := Real.log Y with hL
  set b := Real.log B with hb
  have ht1 : 1 ≤ t := by linarith
  have ht2 : t ≤ t ^ 2 := by nlinarith
  have ht3 : 10000 * t ≤ t ^ 3 := by nlinarith
  have ht5 : t ^ 5 = t ^ 3 * t ^ 2 := by ring
  have hbL : 10000 * t * b ≤ L := by
    have : 10000 * t * b ≤ t ^ 3 * (8 * t ^ 2) :=
      mul_le_mul ht3 hBt hlB.le (by positivity)
    nlinarith
  have htb : b ≤ t * b := by nlinarith
  have ht2L : t ^ 2 ≤ L := by
    have : t ^ 2 ≤ t ^ 5 := pow_le_pow_right₀ ht1 (by norm_num)
    nlinarith [sq_nonneg t]
  have hL0 : 0 < L := by linarith
  have hYe : Y = Real.exp L := (Real.exp_log hY).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Real.rpow_def_of_pos hB0, hYe]
    apply Real.exp_le_exp.2
    nlinarith
  · unfold Formalism.HermitianLattices.GL2PrimeSums.rhoErr
    have e1 : -cr * L / b ≤ -cr * t := by
      rw [div_le_iff₀ hlB]
      have : t * b ≤ L := by nlinarith
      nlinarith
    have e2 : -cr * √L ≤ -cr * t := by
      have : t ≤ √L := Real.le_sqrt_of_sq_le ht2L
      nlinarith
    have f1 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 e1) hCr.le
    have f2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 e2) hCr.le
    linarith
  · rw [Real.rpow_def_of_pos hB0, Real.rpow_def_of_pos hY, one_mul]
    apply Real.exp_le_exp.2
    nlinarith
  · rw [Real.rpow_def_of_pos hB0, Real.rpow_def_of_pos hY, mul_one, le_div_iff₀ hL0, ← hL, ← hb]
    have g1 : L ≤ 40 * Real.exp (L / 40) := by
      have := Real.add_one_le_exp (L / 40)
      linarith
    have g2 : 40 * Real.exp (-(1 / 20) * L) ≤ c := by
      have : Real.exp (-(1 / 20) * L) ≤ Real.exp (-(1 / 20) * t) := Real.exp_le_exp.2 (by linarith)
      linarith
    calc Real.exp (L * (9 / 10)) * L ≤ Real.exp (L * (9 / 10)) * (40 * Real.exp (L / 40)) := by gcongr
      _ = 40 * Real.exp (L * (9 / 10) + L / 40) := by rw [Real.exp_add]; ring
      _ ≤ 40 * Real.exp (-(1 / 20) * L + b * (-6) + L) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
          linarith
      _ = 40 * Real.exp (-(1 / 20) * L) * Real.exp (b * (-6)) * Real.exp L := by
          rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ c * Real.exp (b * (-6)) * Real.exp L := by gcongr
      _ = c * Real.exp (b * (-6)) * Y := by rw [← hYe]
end GlobalTheory.Mem.An.ManyNormPrimes
