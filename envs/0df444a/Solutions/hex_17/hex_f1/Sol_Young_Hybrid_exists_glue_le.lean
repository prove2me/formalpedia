-- Prove2me | solution 1 for Young.Hybrid.exists_glue_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:22:31.347632+00:00
-- url     : https://prove2.me/submissions/c46cdff1-3edf-4a62-8999-565d9d8a136e

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_77.hex_1b.Def_Young_Hybrid_Averaging
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_bd.hex_fd.Def_Young_Hybrid_DyadicPartition
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_b0.hex_b8.Def_Young_Hybrid_MainDBil
import Definitions.hex_a3.hex_97.Def_Young_Hybrid_MainKey
import Definitions.hex_31.hex_d4.Def_Young_Hybrid_MainPair
import Definitions.hex_9f.hex_37.Def_Young_Hybrid_MainReduce
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_fc.hex_57.Def_Young_Hybrid_Prop53Bound
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_15.hex_24.Def_Young_Hybrid_Prop53Sep
import Definitions.hex_7e.hex_d8.Def_Young_Hybrid_Prop53Shift
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_0f.hex_86.Def_Young_Hybrid_SInftyCount
import Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
import Definitions.hex_64.hex_d3.Def_Young_Hybrid_SInftyDual
import Definitions.hex_70.hex_57.Def_Young_Hybrid_SInftyFam
import Definitions.hex_85.hex_5f.Def_Young_Hybrid_SInftyLine
import Definitions.hex_b2.hex_96.Def_Young_Hybrid_SInftyMainShift
import Definitions.hex_14.hex_90.Def_Young_Hybrid_SInftyNear
import Definitions.hex_45.hex_21.Def_Young_Hybrid_SInftyPieces
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_f8.hex_1c.Def_Young_Hybrid_SInftyReduce
import Definitions.hex_7b.hex_d0.Def_Young_Hybrid_SInftySep
import Definitions.hex_c1.hex_e6.Def_Young_Hybrid_SInftyTotal
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_8b.hex_34.Def_Young_Hybrid_ShiftT
import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_42.hex_25.Def_Young_Hybrid_WeightBil
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_aa.hex_d2.Thm_Young_Hybrid_sum_gcd_mult_le
import Theorems.hex_1c.hex_fc.Thm_Young_Hybrid_sum_norm_redCoeff_sq
import Theorems.hex_e9.hex_d3.Thm_Young_Hybrid_sum_pairs_reduced
import Mathlib

/-!
# Glueing the per-`g` bounds of the main term (blueprint, Section 5.5)

A bilinear form whose weight depends only on the gcd coordinates is reduced, via
`sum_pairs_reduced`, to forms in the reduced coefficients `A^{g,e}`; a uniform bound for those
gives a bound for the original form, with the multiplicity `N^ε` of `sum_gcd_mult_le`.
-/

open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius

namespace Young.Hybrid





end Young.Hybrid



open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius
open Young
open Young.Hybrid

open scoped Classical in
/-- **Glueing.** A bound `F ‖A^{g,e}‖²` for every reduced form gives `F C N^ε ‖α‖²`. -/
theorem solution {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℝ) (α : ℕ × ℕ → ℂ) (R : ℕ → ℕ → ℕ → ℂ) (F : ℝ), 0 ≤ N → 0 ≤ F →
    (∀ g₁ ∈ Icc 1 ⌊N⌋₊, ∀ g₂ ∈ Icc 1 ⌊N⌋₊, ∀ e₁ e₂ : ℕ,
      ‖∑ u ∈ pairs (N / (g₁ * g₂)), ∑ v ∈ pairs (N / (g₁ * g₂)),
          redCoeff N α g₁ g₂ e₁ e₂ u * conj (redCoeff N α g₁ g₂ e₁ e₂ v) *
            R (g₁ * g₂) (u.1 * v.2) (v.1 * u.2)‖ ≤
        F * ∑ u ∈ pairs (N / (g₁ * g₂)), ‖redCoeff N α g₁ g₂ e₁ e₂ u‖ ^ 2) →
    ‖∑ x ∈ pairs N, ∑ y ∈ pairs N, α x * conj (α y) *
        R (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2) (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
          (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)‖ ≤
      F * (C * N ^ ε * ∑ x ∈ pairs N, ‖α x‖ ^ 2) := by
  obtain ⟨C, hC, hmult⟩ := sum_gcd_mult_le hε
  refine ⟨C, hC, fun N α R F hN hF h ↦ ?_⟩
  rw [sum_pairs_reduced]
  have hμ : ∀ e : ℕ, ‖(μ e : ℂ)‖ ≤ 1 := fun e ↦ by
    rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one
  calc _ ≤ ∑ g₁ ∈ Icc 1 ⌊N⌋₊, ∑ g₂ ∈ Icc 1 ⌊N⌋₊, ∑ e₁ ∈ Icc 1 ⌊N⌋₊, ∑ e₂ ∈ Icc 1 ⌊N⌋₊,
          F * ∑ x ∈ pairs N, (if g₁ * e₁ ∣ x.1 ∧ g₂ * e₂ ∣ x.2 then ‖α x‖ ^ 2 else 0) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun g₁ hg₁ ↦ ?_)
        refine (norm_sum_le _ _).trans (sum_le_sum fun g₂ hg₂ ↦ ?_)
        refine (norm_sum_le _ _).trans (sum_le_sum fun e₁ _ ↦ ?_)
        refine (norm_sum_le _ _).trans (sum_le_sum fun e₂ _ ↦ ?_)
        have hg₁0 : g₁ ≠ 0 := by have := (mem_Icc.1 hg₁).1; omega
        have hg₂0 : g₂ ≠ 0 := by have := (mem_Icc.1 hg₂).1; omega
        rw [norm_mul, norm_mul, ← sum_norm_redCoeff_sq α hg₁0 hg₂0 e₁ e₂]
        calc ‖(μ e₁ : ℂ)‖ * ‖(μ e₂ : ℂ)‖ * _ ≤ 1 * 1 * (F * ∑ u ∈ pairs (N / (g₁ * g₂)),
              ‖redCoeff N α g₁ g₂ e₁ e₂ u‖ ^ 2) := by
              gcongr
              · exact hμ e₁
              · exact hμ e₂
              · exact h g₁ hg₁ g₂ hg₂ e₁ e₂
          _ = _ := by ring
    _ ≤ F * (C * N ^ ε * ∑ x ∈ pairs N, ‖α x‖ ^ 2) := by
        simp only [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hmult N α hN) hF
