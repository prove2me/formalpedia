-- Prove2me | solution 1 for Young.Hybrid.norm_dyadic_form_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:22:30.825911+00:00
-- url     : https://prove2.me/submissions/78e03327-9b41-4afa-8424-a0f05f0b8a30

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
import Theorems.hex_3b.hex_0b.Thm_Young_Hybrid_mem_primFam
import Theorems.hex_fd.hex_99.Thm_Young_Hybrid_norm_family_le
import Theorems.hex_c7.hex_15.Thm_Young_Hybrid_sum_allPrim_dyadic
import Mathlib

set_option maxHeartbeats 1600000

/-!
# The error sum `𝒟` as separated bilinear forms (blueprint, Section 5.5)

For fixed `g`, the bilinear form `Σ_{u,v} A_u \bar A_v R_𝒟(g; u₁v₂, v₁u₂)` is expanded into
pieces indexed by `(d, r₀, S, χ)`: Möbius over `d ∣ g`, the `(kg)`-smooth `r₀`, the separation
subsets `S` of `δ_{kg u₁u₂v₁v₂}(1)`, and the primitive characters `χ`.
-/

open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius

namespace Young.Hybrid

























end Young.Hybrid



set_option maxHeartbeats 1600000
open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius
open Young
open Young.Hybrid

open scoped Classical in
/-- **Dyadic family bound with block-dependent constants.** If `κ` is supported on `c ≤ M` coprime
to `ℓ`, and on each dyadic block `(2^b/2, 2^b]` meeting its support `|κ| ≤ K_b` with
`Δ(2^b, ℓ, U, N) ≤ D_b` for `U ∈ {T/2, T, 2T}` and `K_b D_b ≤ E`, then
`φ(ℓ) |Σ_χ κ(c) formD| ≤ (⌈log₂ M⌉ + 1) B_w (3/2) E (‖A‖² + ‖A'‖²)`. -/
theorem solution (w : YWeight) {T Bw : ℝ} (hT : 0 < T) (hB : ∀ x, w.w x ≤ Bw)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (N : ℝ) (κ : ℕ → ℂ) {M B₀ : ℕ} (hMB : M ≤ B₀)
    (hκs : ∀ c, κ c ≠ 0 → c ≤ M ∧ Nat.Coprime c ℓ) (A A' : ℕ × ℕ → ℂ) {E : ℝ} (hE : 0 ≤ E)
    (hblk : ∀ b < Nat.clog 2 M + 1, (∃ c : ℕ, (2 : ℝ) ^ b / 2 < c ∧ (c : ℝ) ≤ 2 ^ b ∧ κ c ≠ 0) →
      ∃ K D : ℝ, (∀ c : ℕ, (2 : ℝ) ^ b / 2 < c → (c : ℝ) ≤ 2 ^ b → ‖κ c‖ ≤ K) ∧ K * D ≤ E ∧
        ∀ U : ℝ, (U = T / 2 ∨ U = T ∨ U = 2 * T) → YoungBound allΘ (2 ^ b) ℓ U N D) :
    (ℓ.totient : ℝ) * ‖∑ x ∈ allPrim B₀, κ x.1 * formD w T N ℓ A A' x‖ ≤
      (Nat.clog 2 M + 1 : ℕ) * (Bw * (3 / 2 * E *
        (∑ u ∈ pairs N, ‖A u‖ ^ 2 + ∑ u ∈ pairs N, ‖A' u‖ ^ 2))) := by
  have hBw : 0 ≤ Bw := (w.nonneg 0).trans (hB 0)
  set SA := ∑ u ∈ pairs N, ‖A u‖ ^ 2 + ∑ u ∈ pairs N, ‖A' u‖ ^ 2 with hSA
  have hSA0 : 0 ≤ SA := by positivity
  rw [sum_allPrim_dyadic (ℓ := ℓ) hMB _ fun x hx ↦ hκs x.1 (left_ne_zero_of_mul hx)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg _)).trans ?_
  rw [mul_sum]
  refine (sum_le_sum fun b hb ↦ ?_).trans (le_of_eq (by rw [sum_const, card_range, nsmul_eq_mul]))
  by_cases hne : ∃ c : ℕ, (2 : ℝ) ^ b / 2 < c ∧ (c : ℝ) ≤ 2 ^ b ∧ κ c ≠ 0
  swap
  · push_neg at hne
    rw [sum_eq_zero fun x hx ↦ ?_, norm_zero, mul_zero]
    · positivity
    · obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := mem_primFam.1 hx
      have h2' : (x.1 : ℝ) ≤ 2 ^ b :=
        (Nat.cast_le.2 h2).trans (Nat.floor_le (by positivity))
      rw [hne x.1 h3 h2', zero_mul]
  obtain ⟨K, D, hK, hKD, hY⟩ := hblk b (mem_range.1 hb) hne
  obtain ⟨c₀, hc₀1, hc₀2, -⟩ := hne
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK c₀ hc₀1 hc₀2)
  set κ' : ℕ → ℂ := fun c ↦ if (2 : ℝ) ^ b / 2 < c ∧ (c : ℝ) ≤ 2 ^ b then κ c else 0 with hκ'
  have hκ'b : ∀ c, ‖κ' c‖ ≤ K := fun c ↦ by
    simp only [hκ']
    split_ifs with h
    · exact hK c h.1 h.2
    · simpa using hK0
  have hsum : ∑ x ∈ primFam (2 ^ b) ℓ, κ x.1 * formD w T N ℓ A A' x =
      ∑ x ∈ primFam (2 ^ b) ℓ, κ' x.1 * formD w T N ℓ A A' x := by
    refine sum_congr rfl fun x hx ↦ ?_
    obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := mem_primFam.1 hx
    have h2' : (x.1 : ℝ) ≤ 2 ^ b :=
      (Nat.cast_le.2 h2).trans (Nat.floor_le (by positivity))
    simp only [hκ', if_pos (And.intro h3 h2')]
  rw [hsum]
  have h := norm_family_le w hT hB hℓ (2 ^ b) N κ' hκ'b A A'
  unfold formD
  refine h.trans ?_
  have hb' : ∀ U, (U = T / 2 ∨ U = T ∨ U = 2 * T) →
      (youngSum allΘ (2 ^ b) ℓ U N A + youngSum allΘ (2 ^ b) ℓ U N A') / 2 ≤ D * SA / 2 := by
    intro U hU
    have h1 := hY U hU A
    have h2 := hY U hU A'
    rw [hSA, mul_add]
    linarith
  have := add_le_add (add_le_add (hb' (T / 2) (Or.inl rfl)) (hb' T (Or.inr (Or.inl rfl))))
    (hb' (2 * T) (Or.inr (Or.inr rfl)))
  calc K * Bw * ((youngSum allΘ (2 ^ b) ℓ (T / 2) N A + youngSum allΘ (2 ^ b) ℓ (T / 2) N A') / 2 +
          (youngSum allΘ (2 ^ b) ℓ T N A + youngSum allΘ (2 ^ b) ℓ T N A') / 2 +
          (youngSum allΘ (2 ^ b) ℓ (2 * T) N A + youngSum allΘ (2 ^ b) ℓ (2 * T) N A') / 2)
      ≤ K * Bw * (D * SA / 2 + D * SA / 2 + D * SA / 2) :=
        mul_le_mul_of_nonneg_left this (mul_nonneg hK0 hBw)
    _ = Bw * (3 / 2 * (K * D) * SA) := by ring
    _ ≤ Bw * (3 / 2 * E * SA) := by gcongr
