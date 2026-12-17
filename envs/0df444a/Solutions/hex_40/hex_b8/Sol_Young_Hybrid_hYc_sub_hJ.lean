-- Prove2me | solution 1 for Young.Hybrid.hYc_sub_hJ
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:48:06.932546+00:00
-- url     : https://prove2.me/submissions/5d6a22a9-3924-4ce2-b757-3c65f2adb6ca

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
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
import Definitions.hex_a3.hex_97.Def_Young_Hybrid_MainKey
import Definitions.hex_31.hex_d4.Def_Young_Hybrid_MainPair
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
import Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
import Definitions.hex_64.hex_d3.Def_Young_Hybrid_SInftyDual
import Definitions.hex_b2.hex_96.Def_Young_Hybrid_SInftyMainShift
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_1c.hex_ba.Thm_Young_Hybrid_omega0_eq_zero
import Theorems.hex_3f.hex_3f.Thm_Young_Hybrid_sum_omega0_eq_one
import Mathlib

/-!
# The key Möbius identity for the main term (blueprint, Section 5.5)

For coprime `g, k` and `D ≠ 0`,
`∑_{d ∣ g} μ(d) ∑_{r₀ ∣ (kg)^∞} [d k r₀ ∣ D] F(d r₀) = ∑_{r ∣ k^∞} [k r ∣ D] F(r)`.
Grouping by `n = d r₀`, the weight of `n` is `∑_{d ∣ (g, n)} μ(d) = [(g, n) = 1]`.
-/

open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius

namespace Young.Hybrid





































theorem omega0_dyadic_eq_zero {D : ℝ} {J₀ j : ℕ} (hD : D ≤ 2 ^ J₀) (hj : J₀ + 2 ≤ j) :
    omega0 (2 * D / 2 ^ j) = 0 := by
  refine omega0_eq_zero fun h ↦ ?_
  have h1 := h.1
  have hp : (2 : ℝ) ^ j = 2 ^ J₀ * 4 * 2 ^ (j - (J₀ + 2)) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]; congr 1; omega
  have h4 : (1 : ℝ) ≤ 2 ^ (j - (J₀ + 2)) := one_le_pow₀ (by norm_num)
  have hpos : (0 : ℝ) < 2 ^ j := by positivity
  rw [lt_div_iff₀ hpos] at h1
  have : (2 : ℝ) ^ J₀ * 4 ≤ 2 ^ j := by rw [hp]; nlinarith [pow_pos (two_pos (α := ℝ)) J₀]
  nlinarith [pow_pos (two_pos (α := ℝ)) J₀]



end Young.Hybrid



open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius
open Young
open Young.Hybrid

/-- **`1[n ≤ Y_c] − h_J = h_Ω`** for `1 ≤ D ≤ 2^{J₀}`, `J₀ ≤ J` and `4·2^{J₀+1}/(kQ) ≤ Y_c`. -/
theorem solution {Q : ℝ} (hQ : 0 < Q) {k : ℕ} (hk : k ≠ 0) {J J₀ D : ℕ} {Yc : ℝ} (hD1 : 1 ≤ D)
    (hDJ : (D : ℝ) ≤ 2 ^ J₀) (hJJ : J₀ ≤ J) (hYc : 4 * 2 ^ (J₀ + 1) / (k * Q) ≤ Yc) (n : ℕ) :
    (if ((n : ℕ) : ℝ) ≤ Yc then (1 : ℂ) else 0) - hJ Q k J D n = hOm Q k J₀ D Yc n := by
  have hJ' : hJ Q k J D n = ∑ j ∈ range (J₀ + 2), if ((n : ℕ) : ℝ) ≤ 4 * 2 ^ j / (k * Q) then
      (omega0 (2 * (D : ℝ) / 2 ^ j) : ℂ) else 0 := by
    unfold hJ
    symm
    refine sum_subset (range_subset_range.2 (by omega)) fun j _ hj ↦ ?_
    rw [mem_range, not_lt] at hj
    rw [omega0_dyadic_eq_zero hDJ hj]; simp
  have h1 : (1 : ℂ) = ∑ j ∈ range (J₀ + 2), (omega0 (2 * (D : ℝ) / 2 ^ j) : ℂ) := by
    have hD' : (1 / 2 : ℝ) ≤ D := by
      have : (1 : ℝ) ≤ D := by exact_mod_cast hD1
      linarith
    rw [← Complex.ofReal_sum, sum_omega0_eq_one hD' hDJ]
    simp
  have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hmono : ∀ j ∈ range (J₀ + 2), 4 * (2 : ℝ) ^ j / (k * Q) ≤ Yc := by
    intro j hj
    rw [mem_range] at hj
    refine le_trans ?_ hYc
    gcongr
    · norm_num
    · omega
  rw [hJ']
  unfold hOm
  split_ifs with hn
  · rw [h1, ← sum_sub_distrib]
    refine sum_congr rfl fun j hj ↦ ?_
    by_cases hc : ((n : ℕ) : ℝ) ≤ 4 * 2 ^ j / (k * Q)
    · rw [if_pos hc, if_neg (fun h ↦ (not_lt.2 hc) h.1), sub_self]
    · rw [if_neg hc, if_pos ⟨not_le.1 hc, hn⟩, sub_zero]
  · rw [zero_sub, ← sum_neg_distrib]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [if_neg (fun h ↦ hn (h.trans (hmono j hj))), if_neg (fun h ↦ hn h.2), neg_zero]
