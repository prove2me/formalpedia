-- Prove2me | solution 1 for Hadamard.finite_sum_pow_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:54:20.19958+00:00
-- url     : https://prove2.me/submissions/bae185de-5ee3-4903-8ba5-c6b615df63e0

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Algebra.Polynomial.Degree.Defs
import Definitions.hex_31.hex_26.Def_FunctionsOfOneComplexVariable_EntireLog
import Definitions.hex_63.hex_d9.Def_FunctionsOfOneComplexVariable_BorelCaratheodory
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero

set_option autoImplicit false
open Complex Real Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
set_option linter.style.longFile 2900
open Hadamard
namespace Hadamard
theorem _root_.solution (z : ℂ) (h : ℕ) (hz : ‖z‖ ≤ 1) :
    ‖∑ k ∈ Finset.range h, z^(k+1) / (k+1)‖ ≤ h * ‖z‖ := by
  have hsum : ‖∑ k ∈ Finset.range h, z^(k+1) / (k+1)‖
      ≤ ∑ k ∈ Finset.range h, ‖z^(k+1) / (k+1 : ℂ)‖ := by
    simpa using (norm_sum_le (Finset.range h) (fun k => z^(k+1) / (k+1)))
  have hterm : ∀ k : ℕ, ‖z^(k+1) / (k+1 : ℂ)‖ ≤ ‖z‖ := by
    intro k
    have hk_nat : (1 : ℕ) ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have hk_real : (1 : ℝ) ≤ (k + 1 : ℝ) := by
      exact_mod_cast hk_nat
    have hnorm_den : ‖(k + 1 : ℂ)‖ = (k + 1 : ℝ) := by
      have hden : (k + 1 : ℂ) = ((k + 1 : ℕ) : ℂ) := by
        norm_cast
      have hnorm : ‖(k + 1 : ℂ)‖ = ‖((k + 1 : ℕ) : ℂ)‖ :=
        congrArg norm hden
      have hn : ‖((k + 1 : ℕ) : ℂ)‖ = ((k + 1 : ℕ) : ℝ) := Complex.norm_natCast (k + 1)
      have hn_cast : ((k + 1 : ℕ) : ℝ) = (k + 1 : ℝ) := by
        norm_cast
      exact hnorm.trans (hn.trans hn_cast)
    have hden_ge : (1 : ℝ) ≤ ‖(k + 1 : ℂ)‖ := by
      rw [hnorm_den]
      exact hk_real
    have hpow_le : ‖z‖ ^ (k + 1) ≤ ‖z‖ := by
      cases k with
      | zero => simp
      | succ k' =>
          have hk1 : ‖z‖ ^ (Nat.succ k') ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
          calc
            ‖z‖ ^ (Nat.succ (Nat.succ k')) = ‖z‖ ^ (Nat.succ k') * ‖z‖ := by
              simp [pow_succ]
            _ ≤ 1 * ‖z‖ := by
              refine mul_le_mul_of_nonneg_right hk1 (norm_nonneg z)
            _ = ‖z‖ := by ring
    calc
      ‖z ^ (k + 1) / (k + 1 : ℂ)‖
          = ‖z ^ (k + 1)‖ / ‖(k + 1 : ℂ)‖ := by simp
      _ = ‖z‖ ^ (k + 1) / ‖(k + 1 : ℂ)‖ := by simp
      _ ≤ ‖z‖ ^ (k + 1) := by
            refine div_le_self (pow_nonneg (norm_nonneg z) _) hden_ge
      _ ≤ ‖z‖ := hpow_le
  have hsum_le : (∑ k ∈ Finset.range h, ‖z^(k+1) / (k+1 : ℂ)‖) ≤ ∑ k ∈ Finset.range h, ‖z‖ := by
    refine Finset.sum_le_sum ?_
    intro k hk
    exact hterm k
  have hconst : (∑ k ∈ Finset.range h, ‖z‖) = h * ‖z‖ := by
    simp [Finset.sum_const]
  exact le_trans hsum (le_trans hsum_le (by rw [hconst]))
end Hadamard
