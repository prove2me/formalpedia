-- Prove2me | solution 1 for Young.Hybrid.near_constraint
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:13:24.219112+00:00
-- url     : https://prove2.me/submissions/e2ffb635-6985-42dd-b61e-b5ca8817f99d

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
import Theorems.hex_45.hex_7f.Thm_Young_Hybrid_two_pow_clog_le
import Mathlib

/-!
# Counting the pieces of `H_∞` (blueprint, Prop. 5.5 Step 9)

For box-supported coefficients, a piece that is not far has `M ≍ M'` (the box size) and
`V ≪ M Λ` (`near_facts`).
-/

open Finset Complex
open scoped ComplexConjugate

namespace Young.Hybrid


















section bilin
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius



end bilin

end Young.Hybrid



open Finset Complex
open scoped ComplexConjugate
open Young
open Young.Hybrid

/-- The arithmetic of the `Δ'`-constraint for a near piece. -/
theorem solution {g d k r₀ Mc b : ℕ} {Q T Λ M V M' : ℝ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hr₀ : 1 ≤ r₀) (hQ : 1 ≤ Q) (hT : 1 ≤ T) (hΛ : 0 ≤ Λ) (hM0 : 0 < M) (hV0 : 0 < V)
    (hMc : 1 ≤ Mc) (hMcV : (Mc : ℝ) ≤ 8 * V / (k * Q * r₀)) (hb : b < Nat.clog 2 Mc + 1)
    (hV12 : V < 12 * M) (hVΛ : V < 16 * M * Λ) (hMM' : M < 8 * M') :
    ((g : ℝ) / d) * ((2 : ℝ) ^ b) ^ 2 * ((d * k * r₀ : ℕ) : ℝ) *
        (2 * (4 * T + 2 * Real.pi + 2 * Real.pi * (M / V))) ≤
      32768 * g * M' ^ 2 * (1024 * T * Λ ^ 2 + 1400 * Λ) / (k * Q ^ 2) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr' : (1 : ℝ) ≤ r₀ := by exact_mod_cast hr₀
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hMc' : (1 : ℝ) ≤ Mc := by exact_mod_cast hMc
  have h2b : (2 : ℝ) ^ b ≤ 2 * Mc := by
    calc (2 : ℝ) ^ b ≤ 2 ^ (Nat.clog 2 Mc) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ 2 * Mc := two_pow_clog_le hMc
  have hpi : Real.pi ≤ 4 := Real.pi_le_four
  have hpi0 : 0 < Real.pi := Real.pi_pos
  -- `k r₀ Mc² ≤ 64 V² / (k Q²)`
  have hMc2 : (k : ℝ) * r₀ * Mc ^ 2 ≤ 64 * V ^ 2 / (k * Q ^ 2) := by
    have h1 : (Mc : ℝ) * (k * Q * r₀) ≤ 8 * V := by
      rwa [le_div_iff₀ (by positivity)] at hMcV
    rw [le_div_iff₀ (by positivity)]
    have h2 : ((Mc : ℝ) * (k * Q * r₀)) ^ 2 ≤ (8 * V) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : (k : ℝ) * r₀ * Mc ^ 2 * (k * Q ^ 2) * r₀ = ((Mc : ℝ) * (k * Q * r₀)) ^ 2 := by ring
    have h4 : (k : ℝ) * r₀ * Mc ^ 2 * (k * Q ^ 2) ≤ (k : ℝ) * r₀ * Mc ^ 2 * (k * Q ^ 2) * r₀ :=
      le_mul_of_one_le_right (by positivity) hr'
    nlinarith
  -- `V² sb ≤ M² (1024 T Λ² + 1400 Λ)`
  set sb := 4 * T + 2 * Real.pi + 2 * Real.pi * (M / V) with hsb
  have hVsb : V ^ 2 * sb ≤ M ^ 2 * (1024 * T * Λ ^ 2 + 1400 * Λ) := by
    have e : V ^ 2 * sb = 4 * T * V ^ 2 + 2 * Real.pi * V * V + 2 * Real.pi * M * V := by
      rw [hsb]; field_simp
    rw [e]
    have a1 : V ^ 2 ≤ (16 * M * Λ) ^ 2 := pow_le_pow_left₀ hV0.le hVΛ.le 2
    have a2 : V * V ≤ (12 * M) * (16 * M * Λ) := mul_le_mul hV12.le hVΛ.le hV0.le (by positivity)
    have a3 : M * V ≤ M * (16 * M * Λ) := mul_le_mul_of_nonneg_left hVΛ.le hM0.le
    have b1 : 4 * T * V ^ 2 ≤ 4 * T * (16 * M * Λ) ^ 2 := mul_le_mul_of_nonneg_left a1 (by positivity)
    have b2 : 2 * Real.pi * V * V ≤ 2 * Real.pi * ((12 * M) * (16 * M * Λ)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left a2 (by positivity)
    have b3 : 2 * Real.pi * M * V ≤ 2 * Real.pi * (M * (16 * M * Λ)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left a3 (by positivity)
    have c1 : 2 * Real.pi * ((12 * M) * (16 * M * Λ)) + 2 * Real.pi * (M * (16 * M * Λ)) ≤
        M ^ 2 * (1400 * Λ) := by
      have : 2 * Real.pi * ((12 * M) * (16 * M * Λ)) + 2 * Real.pi * (M * (16 * M * Λ)) =
          M ^ 2 * Λ * (416 * Real.pi) := by ring
      rw [this]
      have : M ^ 2 * Λ * (416 * Real.pi) ≤ M ^ 2 * Λ * 1400 :=
        mul_le_mul_of_nonneg_left (by nlinarith [Real.pi_lt_d2]) (by positivity)
      linarith
    nlinarith
  have hsb0 : 0 ≤ sb := by positivity
  have hM2 : M ^ 2 ≤ 64 * M' ^ 2 := by nlinarith
  calc ((g : ℝ) / d) * ((2 : ℝ) ^ b) ^ 2 * ((d * k * r₀ : ℕ) : ℝ) * (2 * sb)
      = 2 * g * ((2 : ℝ) ^ b) ^ 2 * (k * r₀) * sb := by
        push_cast; field_simp
    _ ≤ 2 * g * (2 * Mc) ^ 2 * (k * r₀) * sb := by gcongr
    _ = 8 * g * ((k : ℝ) * r₀ * Mc ^ 2) * sb := by ring
    _ ≤ 8 * g * (64 * V ^ 2 / (k * Q ^ 2)) * sb := by gcongr
    _ = 512 * g * (V ^ 2 * sb) / (k * Q ^ 2) := by ring
    _ ≤ 512 * g * (M ^ 2 * (1024 * T * Λ ^ 2 + 1400 * Λ)) / (k * Q ^ 2) := by gcongr
    _ ≤ 512 * g * (64 * M' ^ 2 * (1024 * T * Λ ^ 2 + 1400 * Λ)) / (k * Q ^ 2) := by gcongr
    _ = _ := by ring
