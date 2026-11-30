-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.PrimesInProgressions.dhpr_partial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T17:09:01.042356+00:00
-- url     : https://prove2.me/submissions/36efaa81-0f00-43aa-856b-0c4edd481069

import Definitions.hex_6a.hex_84.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_PNTDHPrimeD
import Definitions.hex_76.hex_25.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_PNTDHPrime
import Theorems.hex_01.hex_c1.Thm_Formalism_HermitianLattices_Ext_PrimesInProgressions_dhpr_floor_mono
import Theorems.hex_01.hex_06.Thm_Formalism_HermitianLattices_Ext_PrimesInProgressions_dhpr_hyper_simp
import Theorems.hex_52.hex_27.Thm_Formalism_HermitianLattices_Ext_PrimesInProgressions_dhpr_large
import Theorems.hex_7e.hex_f6.Thm_Formalism_HermitianLattices_Ext_PrimesInProgressions_dhpr_small
import Theorems.hex_d6.hex_e5.Thm_Formalism_HermitianLattices_Ext_PrimesInProgressions_dhpr_term_nonneg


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
theorem _root_.solution {M : ℕ} [NeZero M] (χ₁ : DirichletCharacter ℂ M) (h1 : χ₁ ^ 2 = 1) (k : ℕ)
    {σ CT CH A : ℝ} (hσ : 1 < σ) (hσ2 : σ ≤ 2) (hCT : 0 ≤ CT) (hCH : 0 ≤ CH) (hA0 : 0 ≤ A)
    (hMert : ∀ y : ℝ, 2 ≤ y → ∑ n ∈ Icc 1 ⌊y⌋₊, (Λ n : ℝ) / (n : ℝ) ≤ CT * Real.log y)
    (hHyp : ∀ y x : ℝ, 1 ≤ y → y ≤ x →
      ∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊x⌋₊, (∑ d ∈ n.divisors, χ₁ (d : ZMod M)).re / (n : ℝ) ≤
        A * Real.log (x / y) + CH * M * (Real.log y + 1) / Real.sqrt y)
    (v0 : ℕ) (hv0pos : 0 < v0) (N : ℕ) :
    ∑ n ∈ range N, dhprF χ₁ k σ n ≤ 2 * CT * (v0 : ℝ) ^ (k + 1) +
      (2 * A * (2 * Real.exp 2 * ((k : ℝ) + 2) * (((k : ℝ) + 1) * k.factorial) / (σ - 1) ^ (k + 2))
      + 2 * CH * M * (Real.exp 1 * (((k : ℝ) + 1) * k.factorial) / (σ - 1) ^ (k + 1) *
          (20 * Real.exp (-((v0 : ℝ) / 4))))) := by
  have hη : 0 < σ - 1 := by linarith
  have hvV : v0 ≤ v0 + N := Nat.le_add_right _ _
  have hNZ : N ≤ ⌊Real.exp ((v0 + N : ℕ) : ℝ)⌋₊ := by
    apply Nat.le_floor
    have := Real.add_one_le_exp ((v0 + N : ℕ) : ℝ)
    push_cast at this ⊢
    have : (0 : ℝ) ≤ v0 := Nat.cast_nonneg _
    linarith
  have hYZ := dhpr_floor_mono hvV
  have hrange : range (⌊Real.exp ((v0 + N : ℕ) : ℝ)⌋₊ + 1) =
      insert 0 (Ioc 0 ⌊Real.exp ((v0 + N : ℕ) : ℝ)⌋₊) := by
    ext n; simp only [mem_range, mem_insert, mem_Ioc]; omega
  have hf0 : dhprF χ₁ k σ 0 = 0 := by simp [dhprF]
  have hHyp' : ∀ v : ℕ, ∑ n ∈ Ioc ⌊Real.exp (v : ℝ)⌋₊ ⌊Real.exp ((v + 1 : ℕ) : ℝ)⌋₊,
      (∑ d ∈ n.divisors, χ₁ (d : ZMod M)).re / (n : ℝ) ≤
        A + CH * M * (((v : ℝ) + 1) * Real.exp (-((v : ℝ) / 2))) := by
    intro v
    have h := hHyp (Real.exp (v : ℝ)) (Real.exp ((v + 1 : ℕ) : ℝ))
      (Real.one_le_exp (Nat.cast_nonneg v)) (Real.exp_le_exp.mpr (by push_cast; linarith))
    rwa [dhpr_hyper_simp] at h
  calc ∑ n ∈ range N, dhprF χ₁ k σ n
      ≤ ∑ n ∈ range (⌊Real.exp ((v0 + N : ℕ) : ℝ)⌋₊ + 1), dhprF χ₁ k σ n :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
          (fun n _ _ => dhpr_term_nonneg χ₁ h1 k n σ)
    _ = ∑ n ∈ Ioc 0 ⌊Real.exp ((v0 + N : ℕ) : ℝ)⌋₊, dhprF χ₁ k σ n := by
        rw [hrange, sum_insert (by simp), hf0, zero_add]
    _ = ∑ n ∈ Ioc 0 ⌊Real.exp (v0 : ℝ)⌋₊, dhprF χ₁ k σ n +
          ∑ n ∈ Ioc ⌊Real.exp (v0 : ℝ)⌋₊ ⌊Real.exp ((v0 + N : ℕ) : ℝ)⌋₊, dhprF χ₁ k σ n :=
        (sum_Ioc_consecutive _ (Nat.zero_le _) hYZ).symm
    _ ≤ _ := add_le_add (dhpr_small χ₁ h1 k hσ.le v0 hv0pos hCT hMert)
        (dhpr_large χ₁ h1 k hσ.le rfl hη (by linarith) v0 (v0 + N) hvV hA0 hCH hHyp')
end Formalism.HermitianLattices.Ext.PrimesInProgressions
