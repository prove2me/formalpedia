-- Prove2me | solution 1 for Young.Hybrid.near_facts
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:17:39.26199+00:00
-- url     : https://prove2.me/submissions/09eb77dc-aaf9-4940-ad23-614f6d9ebd54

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
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_8b.hex_34.Def_Young_Hybrid_ShiftT
import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_42.hex_25.Def_Young_Hybrid_WeightBil
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_cc.hex_b5.Thm_Young_Hybrid_box_prod
import Theorems.hex_1c.hex_ba.Thm_Young_Hybrid_omega0_eq_zero
import Mathlib

/-!
# Counting the pieces of `H_∞` (blueprint, Prop. 5.5 Step 9)

For box-supported coefficients, a piece that is not far has `M ≍ M'` (the box size) and
`V ≪ M Λ` (`near_facts`).
-/

open Finset Complex
open scoped ComplexConjugate

namespace Young.Hybrid

theorem mem_Ioo_of_omega0_ne_zero {x : ℝ} (h : omega0 x ≠ 0) : x ∈ Set.Ioo (1 / 2 : ℝ) 2 := by
  by_contra h'; exact h (omega0_eq_zero h')
















section bilin
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius



end bilin

end Young.Hybrid



open Finset Complex
open scoped ComplexConjugate
open Young
open Young.Hybrid

/-- **The near facts.** If a pair with box-supported coefficients contributes to the piece
`(i, j)` with `|log(m₁/m₂)| ≤ Λ`, then `M'/2 < M < 8M'`, `1/2 < V`, `V < 12M` and `V < 16MΛ`,
where `M = 2^i/2`, `V = 2^j/2`, `M' = n₁n₂`. -/
theorem solution {A : ℕ × ℕ → ℂ} {n₁ n₂ : ℝ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hA : BoxSupp A n₁ n₂) {u v : ℕ × ℕ} (hu : A u ≠ 0) (hv : A v ≠ 0) {i j : ℕ} {Λ : ℝ}
    (hlt : v.1 * u.2 < u.1 * v.2)
    (hj : omega0 (2 * ((u.1 * v.2 - v.1 * u.2 : ℕ) : ℝ) / 2 ^ j) ≠ 0)
    (hi : omega0 (2 * ((v.1 * u.2 : ℕ) : ℝ) / 2 ^ i) ≠ 0) (hΛ : |logRatio u v| ≤ Λ) :
    n₁ * n₂ / 2 < (2 : ℝ) ^ i / 2 ∧ (2 : ℝ) ^ i / 2 < 8 * (n₁ * n₂) ∧ 1 / 2 < (2 : ℝ) ^ j / 2 ∧
      (2 : ℝ) ^ j / 2 < 12 * ((2 : ℝ) ^ i / 2) ∧
      (2 : ℝ) ^ j / 2 < 16 * ((2 : ℝ) ^ i / 2) * Λ := by
  obtain ⟨m1lo, m1hi⟩ := box_prod hn₁.le hn₂.le hA hu hv
  obtain ⟨m2lo, m2hi⟩ := box_prod hn₁.le hn₂.le hA hv hu
  set m₁ : ℕ := u.1 * v.2 with hm₁
  set m₂ : ℕ := v.1 * u.2 with hm₂
  have hD : (((m₁ - m₂ : ℕ)) : ℝ) = (m₁ : ℝ) - m₂ := by rw [Nat.cast_sub hlt.le]
  have hD1 : (1 : ℝ) ≤ (m₁ : ℝ) - m₂ := by
    rw [← hD]; exact_mod_cast Nat.sub_pos_of_lt hlt
  obtain ⟨i1, i2⟩ := mem_Ioo_of_omega0_ne_zero hi
  obtain ⟨j1, j2⟩ := mem_Ioo_of_omega0_ne_zero hj
  rw [hD] at j1 j2
  have hpi : (0 : ℝ) < 2 ^ i := by positivity
  have hpj : (0 : ℝ) < 2 ^ j := by positivity
  rw [lt_div_iff₀ hpi] at i1
  rw [div_lt_iff₀ hpi] at i2
  rw [lt_div_iff₀ hpj] at j1
  rw [div_lt_iff₀ hpj] at j2
  have hM' : 0 < n₁ * n₂ := mul_pos hn₁ hn₂
  have hm2pos : (0 : ℝ) < m₂ := lt_of_lt_of_le hM' m2lo
  have hm1pos : (0 : ℝ) < m₁ := by linarith
  -- the log bound
  have hlog : ((m₁ : ℝ) - m₂) / m₁ ≤ Λ := by
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hm1pos hm2pos)
    rw [Real.log_div hm1pos.ne' hm2pos.ne', inv_div] at h1
    have h2 : logRatio u v = Real.log m₁ - Real.log m₂ := rfl
    have h3 : ((m₁ : ℝ) - m₂) / m₁ = 1 - m₂ / m₁ := by field_simp
    rw [h3]
    linarith [le_abs_self (logRatio u v)]
  rw [div_le_iff₀ hm1pos] at hlog
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
  -- `V/2 < D ≤ Λ m₁ < 4 Λ M' < 8 Λ M`
  have hΛ0 : 0 ≤ Λ := (abs_nonneg _).trans hΛ
  nlinarith
