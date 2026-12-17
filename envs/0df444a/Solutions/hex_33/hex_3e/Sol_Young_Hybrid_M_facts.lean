-- Prove2me | solution 1 for Young.Hybrid.M_facts
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:28:51.54424+00:00
-- url     : https://prove2.me/submissions/4f37f918-d8ba-47a2-abb7-7ba1d1cc23c6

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
import Definitions.hex_29.hex_c2.Def_Young_Hybrid_MainAssembly
import Definitions.hex_b0.hex_b8.Def_Young_Hybrid_MainDBil
import Definitions.hex_a3.hex_97.Def_Young_Hybrid_MainKey
import Definitions.hex_83.hex_e8.Def_Young_Hybrid_MainOm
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
import Definitions.hex_8f.hex_1a.Def_Young_Hybrid_SInftyBox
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
import Definitions.hex_1a.hex_1c.Def_Young_Hybrid_Thm16Smooth
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_42.hex_25.Def_Young_Hybrid_WeightBil
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_17.hex_4f.Thm_Young_Hybrid_le_prod_facts
import Mathlib

/-!
# Theorem 1.6: the smooth sum, with the parameters chosen

With `V = Z^η`, `Λ = V/T`, `M = ⌊N⌋²⌈8V⌉`, `J = ⌈log₂ M⌉`, `B = ⌊2Q⌋ + 16M` and, in the box
`[N₁, 2N₁) × [N₂, 2N₂)`, `J₀(g) = ⌈log₂ ⌈4N₁N₂Λ/g⌉⌉`, the box bound applies to every box.
-/

open Finset Complex
open scoped ComplexConjugate

namespace Young.Hybrid















end Young.Hybrid



open Finset Complex
open scoped ComplexConjugate
open Young
open Young.Hybrid

/-- The size facts for `M = ⌊N⌋²⌈8V⌉`. -/
theorem solution {Q T N V Z η : ℝ} {k : ℕ} (hQ : 1 ≤ Q) (hk : 1 ≤ k) (hT : 1 ≤ T) (hN : 1 ≤ N)
    (hZ : Z = Q * k * T * N) (hV : V = Z ^ η) (hη : 0 < η) (hη1 : η ≤ 1) :
    1 ≤ ⌊N⌋₊ * ⌊N⌋₊ * ⌈8 * V⌉₊ ∧ ⌊N⌋₊ * ⌊N⌋₊ ≤ ⌊N⌋₊ * ⌊N⌋₊ * ⌈8 * V⌉₊ ∧
      ((⌊N⌋₊ * ⌊N⌋₊ * ⌈8 * V⌉₊ : ℕ) : ℝ) ≤ 9 * Z ^ 3 ∧
      4 * N * V ≤ ((⌊N⌋₊ * ⌊N⌋₊ * ⌈8 * V⌉₊ : ℕ) : ℝ) := by
  obtain ⟨hZ1, hQZ, hkZ, hTZ, hNZ⟩ := le_prod_facts hQ hk hT hN
  rw [← hZ] at hZ1 hQZ hkZ hTZ hNZ
  have hV1 : 1 ≤ V := by rw [hV]; exact Real.one_le_rpow hZ1 hη.le
  have hVZ : V ≤ Z := by rw [hV]; exact Real.rpow_le_self_of_one_le hZ1 hη1
  have hf1 : 1 ≤ ⌊N⌋₊ := Nat.le_floor (by simpa using hN)
  have hc1 : 1 ≤ ⌈8 * V⌉₊ := Nat.one_le_iff_ne_zero.2 (by
    intro h; rw [Nat.ceil_eq_zero] at h; linarith)
  have hfl : (⌊N⌋₊ : ℝ) ≤ N := Nat.floor_le (by linarith)
  have hfl1 : (1 : ℝ) ≤ ⌊N⌋₊ := by exact_mod_cast hf1
  have hN2 : N ≤ 2 * ⌊N⌋₊ := by
    have := Nat.lt_floor_add_one N
    linarith
  refine ⟨Nat.mul_le_mul (Nat.mul_le_mul hf1 hf1) hc1, Nat.le_mul_of_pos_right _ hc1, ?_, ?_⟩
  · push_cast
    have hc : (⌈8 * V⌉₊ : ℝ) ≤ 9 * Z := by
      have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 8 * V)
      linarith
    calc (⌊N⌋₊ : ℝ) * ⌊N⌋₊ * ⌈8 * V⌉₊ ≤ Z * Z * (9 * Z) := by
          gcongr <;> linarith
      _ = 9 * Z ^ 3 := by ring
  · push_cast
    have hc : 8 * V ≤ (⌈8 * V⌉₊ : ℝ) := Nat.le_ceil _
    calc 4 * N * V ≤ 4 * (2 * ⌊N⌋₊) * V := by gcongr
      _ = ⌊N⌋₊ * (8 * V) := by ring
      _ ≤ ⌊N⌋₊ * ⌊N⌋₊ * (8 * V) := by
          gcongr; nlinarith
      _ ≤ ⌊N⌋₊ * ⌊N⌋₊ * ⌈8 * V⌉₊ := by gcongr
