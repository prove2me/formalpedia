-- Prove2me | solution 1 for Young.Hybrid.exists_Om_form_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:37:36.744896+00:00
-- url     : https://prove2.me/submissions/d617bf56-a2db-49c8-a14d-ceedad6f2ddb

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
import Theorems.hex_56.hex_04.Thm_Young_Hybrid_card_divisors_le_rpow
import Theorems.hex_7e.hex_82.Thm_Young_Hybrid_card_smooth_filter_le
import Theorems.hex_07.hex_aa.Thm_Young_Hybrid_exists_Om_S_le
import Theorems.hex_99.hex_75.Thm_Young_Hybrid_om_form_sep
import Mathlib

set_option maxHeartbeats 1600000

/-!
# The sum `S^{(0)}_{∞,2}` (blueprint, Section 5.5)

The weight `R_Ω(g; m₁, m₂)` is expanded into pieces `(d, r₀, j, i, S, χ)` exactly as the near
pieces of `S_∞`, at `s = 1`, with the conductor weight
`κ_Ω(c) = 1[(c, kg) = 1] 1[4·2^j/(kQ) < r₀c ≤ Y/g] ν_c(1)/φ(c)`.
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

set_option maxHeartbeats 1600000 in
open scoped Classical in
/-- **The `Ω` bilinear bound** for fixed `g`. -/
theorem solution {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : YWeight) (T Bw : ℝ), 2 ≤ T → (∀ x, w.w x ≤ Bw) →
    ∀ (Q Y : ℝ) (k g : ℕ) (J₀ : ℕ → ℕ), 0 < Q → 1 ≤ Y → 1 ≤ k → 1 ≤ g →
    ∀ (N : ℝ) (A : ℕ × ℕ → ℂ) (B : ℕ) (D₀ Kc n₁ n₂ : ℝ), 1 ≤ N → 0 < n₁ → 0 < n₂ →
    BoxSupp A n₁ n₂ → ⌊Y⌋₊ ≤ B → 0 ≤ D₀ →
    4 * Y ^ 2 * k * T * (T * k * Q * Y / (g * (n₁ * n₂)) + 7) ≤ Kc →
    (∀ (X R U : ℝ) (ℓ : ℕ), 1 ≤ X → 1 ≤ R → 1 ≤ U → 1 ≤ ℓ → X ≤ g → X * R ^ 2 * ℓ * U ≤ Kc →
      YoungBound allΘ R ℓ U N (D₀ / X)) →
    ‖∑ u ∈ pairs N, ∑ v ∈ pairs N, A u * conj (A v) * ROm w Q T Y k B J₀ g (u.1 * v.2) (v.1 * u.2)‖ ≤
      ((Nat.clog 2 (⌊N⌋₊ * ⌊N⌋₊) + 2 : ℕ) : ℝ) * ((J₀ g + 2 : ℕ) : ℝ) *
        (C * Bw * (Y * k * g * N) ^ (10 * ε) * (D₀ / (k * Y)) *
          max 1 (Y * T * k * Q / (4 * g * (n₁ * n₂))) * ∑ u ∈ pairs N, ‖A u‖ ^ 2) := by
  obtain ⟨C₁, hC₁, hS⟩ := exists_Om_S_le hε hε1
  obtain ⟨Cs, hCs, hsm⟩ := card_smooth_filter_le hε
  obtain ⟨Cd, hCd, hdiv⟩ := card_divisors_le_rpow hε
  refine ⟨Cd * Cs * C₁, by positivity, ?_⟩
  intro w T Bw hT hB Q Y k g J₀ hQ hY hk hg N A B D₀ Kc n₁ n₂ hN hn₁ hn₂ hA hYB hD₀ hKc hΔ
  have hBw : 0 ≤ Bw := (w.nonneg 0).trans (hB 0)
  have hY0 : (0 : ℝ) < Y := by linarith
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  set W₀ : ℝ := max 1 (Y * T * k * Q / (4 * g * (n₁ * n₂))) with hW₀
  have hW₀1 : 1 ≤ W₀ := le_max_left _ _
  set Z : ℝ := Y * k * g * N with hZ
  set G : ℝ := C₁ * Bw * (g * k * Y) ^ ε * Y ^ (3 * ε) * (k * g * N) ^ (3 * ε) * (D₀ / (k * Y)) * W₀ *
    ∑ u ∈ pairs N, ‖A u‖ ^ 2 with hG
  have hG0 : 0 ≤ G := by
    have : (0 : ℝ) ≤ N := by linarith
    positivity
  set I := Nat.clog 2 (⌊N⌋₊ * ⌊N⌋₊) with hI
  have hIb : ((⌊N⌋₊ * ⌊N⌋₊ : ℕ) : ℝ) ≤ 2 ^ I := by
    exact_mod_cast Nat.le_pow_clog (by norm_num) _
  rw [om_form_sep w J₀ (by omega) (by omega) A hIb]
  -- each `(d, r)` column
  have hdr : ∀ d ∈ g.divisors, ∑ r ∈ Icc 1 B,
      (if (∀ p, p.Prime → p ∣ r → p ∣ k * g) ∧ (r : ℝ) ≤ Y then G else 0) ≤
        Cs * Y ^ ε * ((k * g : ℕ) : ℝ) ^ ε * G := by
    intro d _
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hY1 : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by simpa using hY)
    have hc := hsm (k * g) ⌊Y⌋₊ (by positivity) hY1
    have hsub : (Icc 1 B).filter (fun r ↦ (∀ p, p.Prime → p ∣ r → p ∣ k * g) ∧ (r : ℝ) ≤ Y) ⊆
        (Icc 1 ⌊Y⌋₊).filter (fun r ↦ ∀ p, p.Prime → p ∣ r → p ∣ k * g) := by
      intro r hr
      simp only [mem_filter, mem_Icc] at hr ⊢
      exact ⟨⟨hr.1.1, Nat.le_floor hr.2.2⟩, hr.2.1⟩
    have hcard := card_le_card hsub
    calc (#((Icc 1 B).filter (fun r ↦ (∀ p, p.Prime → p ∣ r → p ∣ k * g) ∧ (r : ℝ) ≤ Y)) : ℝ) * G
        ≤ (#((Icc 1 ⌊Y⌋₊).filter (fun r ↦ ∀ p, p.Prime → p ∣ r → p ∣ k * g)) : ℝ) * G := by
          gcongr
      _ ≤ (Cs * (⌊Y⌋₊ : ℝ) ^ ε * ((k * g : ℕ) : ℝ) ^ ε) * G := by gcongr
      _ ≤ Cs * Y ^ ε * ((k * g : ℕ) : ℝ) ^ ε * G := by
          gcongr; exact Nat.floor_le hY0.le
  have hcol : ∑ d ∈ g.divisors, Cs * Y ^ ε * ((k * g : ℕ) : ℝ) ^ ε * G ≤
      Cd * Cs * C₁ * Bw * Z ^ (10 * ε) * (D₀ / (k * Y)) * W₀ * ∑ u ∈ pairs N, ‖A u‖ ^ 2 := by
    rw [sum_const, nsmul_eq_mul]
    have hD := hdiv g (by omega)
    have hYk : (1 : ℝ) ≤ Y * k := by nlinarith
    have hYkg : (1 : ℝ) ≤ Y * k * g := by nlinarith
    have hZ1 : (1 : ℝ) ≤ Z := by rw [hZ]; nlinarith
    have b1 : (g : ℝ) ≤ Z := by rw [hZ]; nlinarith
    have b2 : Y ≤ Z := by rw [hZ]; nlinarith
    have b3 : ((k * g : ℕ) : ℝ) ≤ Z := by rw [hZ]; push_cast; nlinarith
    have b4 : (g : ℝ) * k * Y ≤ Z := by rw [hZ]; nlinarith
    have b5 : (k : ℝ) * g * N ≤ Z := by rw [hZ]; nlinarith
    have hSA : 0 ≤ ∑ u ∈ pairs N, ‖A u‖ ^ 2 := by positivity
    have hZe : Z ^ (10 * ε) = Z ^ ε * Z ^ ε * Z ^ ε * Z ^ ε * Z ^ (3 * ε) * Z ^ (3 * ε) := by
      rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith),
        ← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
      ring_nf
    calc (#g.divisors : ℝ) * (Cs * Y ^ ε * ((k * g : ℕ) : ℝ) ^ ε * G)
        ≤ (Cd * (g : ℝ) ^ ε) * (Cs * Y ^ ε * ((k * g : ℕ) : ℝ) ^ ε * G) := by gcongr
      _ = Cd * Cs * C₁ * Bw * ((g : ℝ) ^ ε * Y ^ ε * ((k * g : ℕ) : ℝ) ^ ε * (g * k * Y) ^ ε *
            Y ^ (3 * ε) * (k * g * N) ^ (3 * ε)) * (D₀ / (k * Y)) * W₀ * ∑ u ∈ pairs N, ‖A u‖ ^ 2 := by
          rw [hG]; ring
      _ ≤ Cd * Cs * C₁ * Bw * (Z ^ ε * Z ^ ε * Z ^ ε * Z ^ ε * Z ^ (3 * ε) * Z ^ (3 * ε)) *
            (D₀ / (k * Y)) * W₀ * ∑ u ∈ pairs N, ‖A u‖ ^ 2 := by
          gcongr
      _ = _ := by rw [hZe]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ range (I + 2), ‖∑ d ∈ g.divisors, ∑ r ∈ Icc 1 B, ∑ j ∈ range (J₀ g + 2),
        ∑ S ∈ (primeBox (k * g) N).powerset,
          (μ d : ℂ) * (if ∀ p, p.Prime → p ∣ r → p ∣ k * g then 1 else 0) * (∏ p ∈ S, sepF 1 p) *
            ∑ x ∈ allPrim B, kapOm Q Y k g r j x.1 *
              formK w T N (d * k * r) (2 ^ i / 2) (2 ^ j / 2) (sepCoeff A (k * g) S 1)
                (sepCoeff' A (k * g) S 1) x‖
      ≤ ∑ i ∈ range (I + 2), ∑ d ∈ g.divisors, ∑ r ∈ Icc 1 B, ∑ j ∈ range (J₀ g + 2),
          (if (∀ p, p.Prime → p ∣ r → p ∣ k * g) ∧ (r : ℝ) ≤ Y then G else 0) := by
        refine sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans (sum_le_sum fun d hd ↦
          (norm_sum_le _ _).trans (sum_le_sum fun r hr ↦ (norm_sum_le _ _).trans
            (sum_le_sum fun j _ ↦ ?_)))
        exact hS w T Bw hT hB Q Y k g d r i j hQ hY hk (Nat.dvd_of_mem_divisors hd) hg
          (mem_Icc.1 hr).1 N A B D₀ Kc n₁ n₂ hN hn₁ hn₂ hA hYB hD₀ hKc hΔ
    _ = ((I + 2 : ℕ) : ℝ) * ((J₀ g + 2 : ℕ) : ℝ) * ∑ d ∈ g.divisors, ∑ r ∈ Icc 1 B,
          (if (∀ p, p.Prime → p ∣ r → p ∣ k * g) ∧ (r : ℝ) ≤ Y then G else 0) := by
        rw [sum_const, card_range, nsmul_eq_mul]
        simp only [sum_const, card_range, nsmul_eq_mul, ← mul_sum]
        ring
    _ ≤ ((I + 2 : ℕ) : ℝ) * ((J₀ g + 2 : ℕ) : ℝ) *
          (Cd * Cs * C₁ * Bw * Z ^ (10 * ε) * (D₀ / (k * Y)) * W₀ * ∑ u ∈ pairs N, ‖A u‖ ^ 2) := by
        gcongr
        exact (sum_le_sum hdr).trans hcol
    _ = _ := by ring
