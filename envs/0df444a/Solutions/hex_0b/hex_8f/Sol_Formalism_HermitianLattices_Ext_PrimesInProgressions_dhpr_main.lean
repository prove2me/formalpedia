-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.PrimesInProgressions.dhpr_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:11:07.046913+00:00
-- url     : https://prove2.me/submissions/c86a4e70-3627-4d46-8f4e-36dc41ecf885

import Definitions.hex_6a.hex_84.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_PNTDHPrimeD
import Definitions.hex_76.hex_25.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_PNTDHPrime
import Theorems.hex_34.hex_80.Thm_Formalism_HermitianLattices_Ext_PrimesInProgressions_dhpr_partial
import Theorems.hex_a2.hex_db.Thm_Formalism_HermitianLattices_Ext_PrimesInProgressions_dhpr_arith
import Theorems.hex_bc.hex_d0.Thm_Formalism_HermitianLattices_Ext_PrimesInProgressions_dhpr_hasSum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Complex Classical
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.PrimesInProgressions
open Formalism.HermitianLattices.Ext.LogarithmicIntegralBounds Formalism.ZeroFreeDirichlet
open LSeries ArithmeticFunction DirichletCharacter
namespace Formalism.HermitianLattices.Ext.PrimesInProgressions
theorem _root_.solution {M : ℕ} [NeZero M] (χ₁ : DirichletCharacter ℂ M) (k : ℕ) {β₁ σ CH CD CT C : ℝ}
    (hM : 3 ≤ M) (h1 : χ₁ ^ 2 = 1) (hβ1 : β₁ < 1) (hσ : 1 < σ) (hσ2 : σ ≤ 2)
    (hCH : 0 ≤ CH) (hCD : 0 ≤ CD) (hCT : 0 ≤ CT)
    (hC1 : 30 * CD ≤ C) (hC2 : 18 * CT + 9 ≤ C) (hC3 : 110 * CH ≤ C)
    (hA : ‖DirichletCharacter.LFunction χ₁ 1‖ ≤ CD * Real.log (3 * M) ^ 2 * (1 - β₁))
    (hMert : ∀ y : ℝ, 2 ≤ y → ∑ n ∈ Icc 1 ⌊y⌋₊, (Λ n : ℝ) / (n : ℝ) ≤ CT * Real.log y)
    (hHyp : ∀ y x : ℝ, 1 ≤ y → y ≤ x →
      ∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊x⌋₊, (∑ d ∈ n.divisors, χ₁ (d : ZMod M)).re / (n : ℝ) ≤
        ‖DirichletCharacter.LFunction χ₁ 1‖ * Real.log (x / y)
          + CH * M * (Real.log y + 1) / Real.sqrt y) :
    ((-1 : ℂ) ^ k * (iteratedDeriv k (negLD (1 : DirichletCharacter ℂ M)) (σ : ℂ)
        + iteratedDeriv k (negLD χ₁) (σ : ℂ))).re / (k.factorial : ℝ) ≤
      C * (1 - β₁) * Real.log (3 * M) ^ 2 * (k + 2) ^ 2 / (σ - 1) ^ (k + 2)
        + (C * Real.log (3 * M)) ^ (k + 1) / (k.factorial : ℝ)
        + C * (k + 2) * Real.log (3 * M) ^ 2 / (M * (σ - 1) ^ (k + 1)) := by
  have hM3 : (3 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hlogM : 0 < Real.log M := Real.log_pos (by linarith)
  have hlogM3 : Real.log M ≤ Real.log (3 * M) := Real.log_le_log hM0 (by linarith)
  have hd9 := Real.exp_one_lt_d9
  have hℓ1 : 1 ≤ Real.log (3 * M) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    norm_num at hd9
    linarith
  have hF : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hA0 : 0 ≤ ‖DirichletCharacter.LFunction χ₁ 1‖ := norm_nonneg _
  have hS : HasSum (dhprF χ₁ k σ) _ := dhpr_hasSum χ₁ k hσ
  have hv0a : 8 * Real.log M ≤ (⌈8 * Real.log M⌉₊ : ℝ) := Nat.le_ceil _
  have hv0b : (⌈8 * Real.log M⌉₊ : ℝ) < 8 * Real.log M + 1 := Nat.ceil_lt_add_one (by positivity)
  have hv0pos : 0 < ⌈8 * Real.log M⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have hexp : Real.exp (-((⌈8 * Real.log M⌉₊ : ℝ) / 4)) ≤ 1 / (M : ℝ) ^ 2 := by
    have h2 : Real.exp (-(2 * Real.log M)) = 1 / (M : ℝ) ^ 2 := by
      rw [Real.exp_neg, show 2 * Real.log M = Real.log ((M : ℝ) ^ 2) by
        rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity), one_div]
    rw [← h2]; exact Real.exp_le_exp.mpr (by linarith)
  have hle := le_of_tendsto' hS.tendsto_sum_nat
    (dhpr_partial χ₁ h1 k hσ hσ2 hCT hCH hA0 hMert hHyp _ hv0pos)
  rw [div_le_iff₀ hF]
  refine hle.trans ?_
  exact dhpr_arith k hCT hCD hCH hC1 hC2 hC3 hM0 hℓ1 (Nat.cast_nonneg _) (by linarith) hA0 hA
    (by linarith) (by linarith) hF (Real.exp_pos _).le hexp
end Formalism.HermitianLattices.Ext.PrimesInProgressions
