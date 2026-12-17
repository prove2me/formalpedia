-- Prove2me | solution 1 for Young.Hybrid.exists_near_piece_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:26:24.139876+00:00
-- url     : https://prove2.me/submissions/7a37acdc-af7d-4407-8704-c6a590a3f9a9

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
import Theorems.hex_01.hex_9c.Thm_Young_Hybrid_exists_near_bound
import Theorems.hex_e6.hex_4f.Thm_Young_Hybrid_near_piece_eq
import Theorems.hex_fc.hex_1d.Thm_Young_Hybrid_norm_kappaInf_le
import Theorems.hex_7f.hex_19.Thm_Young_Hybrid_pieceP_eq_zero_of_not_smooth
import Theorems.hex_83.hex_b0.Thm_Young_Hybrid_sum_sepCoeff_le
import Mathlib

/-!
# `H_∞` as a sum of pieces (blueprint, Prop. 5.5 Steps 8–9)

For fixed `g = g₁g₂` and reduced coefficients `A` on `pairs N`, the bilinear form
`Σ_{u,v} A_u \bar{A_v} restInf(g, u₁v₂, v₁u₂, t)` is `Σ_{d | g} μ(d) Σ_{j, r₀, i} P(d, j, r₀, i)`,
where `P` carries the `m₂`-range `ω₀(2m₂/2^i)` (`bilin_restInf_eq`). Each `P` is either a near
piece (bounded in `SInftyNear`) or a far piece, where `ŵ` is small.
-/

open Finset ArithmeticFunction Complex
open scoped ArithmeticFunction.Moebius ComplexConjugate

namespace Young.Hybrid
























end Young.Hybrid



open Finset ArithmeticFunction Complex
open scoped ArithmeticFunction.Moebius ComplexConjugate
open Young
open Young.Hybrid

open scoped Classical in
/-- **The near piece bound, with the sizes of `κ` and of the separated coefficients inserted.** -/
theorem solution {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : YWeight) (T Bw : ℝ), 0 < T → (∀ x, w.w x ≤ Bw) →
    ∀ (Q : ℝ) (k g d r₀ : ℕ), 1 ≤ Q → 1 ≤ k → d ∣ g → g ≠ 0 → 1 ≤ r₀ →
    ∀ (A : ℕ × ℕ → ℂ) (N : ℝ) (B₀ i j Mc : ℕ) (t : ℝ), 0 ≤ N → Mc ≤ B₀ →
    (∀ c : ℕ, ((r₀ * c : ℕ) : ℝ) ≤ 4 * 2 ^ j / (k * Q) → c ≤ Mc) →
    ∀ sb D : ℝ, 0 ≤ D → 4 * T ≤ sb → 2 * Real.pi / min ((2 ^ j / 2) / (2 ^ i / 2)) 1 ≤ sb →
    (∀ b : ℕ, b < Nat.clog 2 Mc + 1 → YoungBound allΘ (2 ^ b) (d * k * r₀) (2 * sb) N D) →
    ‖pieceP w Q T ε k g d r₀ A N B₀ i j t‖ ≤
      (Nat.clog 2 Mc + 1 : ℕ) * (((d * k * r₀).totient : ℝ)⁻¹ *
        ((Q ^ 2 * (k : ℝ) ^ 2 * r₀) * ((2 : ℝ) ^ j / 2) ^ (3 * ε - 1) *
          (C * (1 + ‖(ε : ℂ) + t * I‖) ^ 4 * Bw * (T * min ((2 ^ j / 2) / (2 ^ i / 2)) 1) * D))) *
        (((k * g : ℕ) : ℝ) * N) ^ (3 * ε) * ∑ u ∈ pairs N, ‖A u‖ ^ 2 := by
  obtain ⟨C₁, hC₁, hnear⟩ := exists_near_bound
  obtain ⟨Kκ, hKκ, hκ⟩ := norm_kappaInf_le hε hε1
  obtain ⟨K₃, hK₃, h₃⟩ := sum_sepCoeff_le hε
  refine ⟨Kκ * C₁ * K₃, by positivity, ?_⟩
  intro w T Bw hT hB Q k g d r₀ hQ hk hd hg hr₀ A N B₀ i j Mc t hN0 hMc hMc' sb D hD hs4 hsc hY
  have hk0 : k ≠ 0 := by omega
  have hd0 : d ≠ 0 := by rintro rfl; exact hg (zero_dvd_iff.1 hd)
  by_cases hsm : ∀ p, p.Prime → p ∣ r₀ → p ∣ k * g
  swap
  · rw [pieceP_eq_zero_of_not_smooth w Q T ε d hsm, norm_zero]
    have hBw : 0 ≤ Bw := (w.nonneg 0).trans (hB 0)
    have : (0 : ℝ) ≤ min ((2 : ℝ) ^ j / 2 / (2 ^ i / 2)) 1 := le_min (by positivity) zero_le_one
    lift T to NNReal using hT.le
    lift D to NNReal using hD
    lift Bw to NNReal using hBw
    lift C₁ to NNReal using hC₁
    lift N to NNReal using hN0
    positivity
  have hℓ : 0 < d * k * r₀ := by positivity
  have hQ0 : (0 : ℝ) < Q := by linarith
  have e := near_piece_eq w hQ0 hε (T := T) (d := d) hk0 hg (by omega) hsm A N B₀ i j t
  have hb := hnear w T Bw hT hB Q ε hε (by linarith) k g d r₀ hk0 hd hg hsm hℓ A N B₀ i j Mc t
    hMc hMc' _ (fun c ↦ hκ Q k g r₀ j t c hQ hk hr₀) sb D hD hs4 hsc hY _
    (h₃ A (k * g) (by positivity) N _ (by simp))
  have hP : pieceP w Q T ε k g d r₀ A N B₀ i j t = _ := e
  rw [hP]
  refine hb.trans (le_of_eq ?_)
  ring
