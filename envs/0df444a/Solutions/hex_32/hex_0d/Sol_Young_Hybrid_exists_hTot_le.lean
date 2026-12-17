-- Prove2me | solution 1 for Young.Hybrid.exists_hTot_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:35:57.985488+00:00
-- url     : https://prove2.me/submissions/b226f882-6a43-4683-9393-22a5277a5bc7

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
import Theorems.hex_9b.hex_a2.Thm_Young_Hybrid_boxSupp_redCoeff
import Theorems.hex_56.hex_04.Thm_Young_Hybrid_card_divisors_le_rpow
import Theorems.hex_b9.hex_e9.Thm_Young_Hybrid_card_pairs_le_sq
import Theorems.hex_7e.hex_82.Thm_Young_Hybrid_card_smooth_filter_le
import Theorems.hex_ab.hex_11.Thm_Young_Hybrid_exists_bilin_restInf_le
import Theorems.hex_4c.hex_41.Thm_Young_Hybrid_hTot_eq_reduced
import Theorems.hex_aa.hex_d2.Thm_Young_Hybrid_sum_gcd_mult_le
import Theorems.hex_1c.hex_fc.Thm_Young_Hybrid_sum_norm_redCoeff_sq
import Mathlib

/-!
# The total shifted term `O₊'` (blueprint, Prop. 5.5 Step 9)

Summing the bound of `SInftyCount` over the gcd parameters `(g₁, g₂, e₁, e₂)` bounds `H_∞(y)`, and
the rapid decay of `Φ(y)` bounds `O₊' = (1/2π) ∫ Φ(y) H_∞(y) dy`.
-/

open Finset Complex MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid



















section total
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius



end total






end Young.Hybrid



open Finset Complex MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

set_option maxHeartbeats 2000000 in
open scoped Classical in
/-- **The bound for `H_∞(y)`**, for box-supported `α`, given `Δ'`-type bounds with constraint
`K_c`. -/
theorem solution {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (w : YWeight) (n : ℕ) :
    ∃ Cn Cf Kp Cd Cs Cm : ℝ, 0 ≤ Cn ∧ 0 ≤ Cf ∧ 0 < Kp ∧ 1 ≤ Cd ∧ 1 ≤ Cs ∧ 1 ≤ Cm ∧
    ∀ (T Bw : ℝ), 1 ≤ T → (∀ x, w.w x ≤ Bw) → ∀ (Q : ℝ) (k : ℕ), 1 ≤ Q → 1 ≤ k →
    ∀ (α : ℕ × ℕ → ℂ) (N N₁ N₂ : ℝ) (B J : ℕ) (t : ℝ), 1 ≤ N → 0 < N₁ → 0 < N₂ →
    BoxSupp α N₁ N₂ → N ≤ 8 * (N₁ * N₂) → N₁ * N₂ ≤ N → 1 ≤ B →
    4 * 2 ^ (J + 1) / (k * Q) ≤ B →
    ∀ Lam Kc D₀ : ℝ, 0 < Lam → 0 ≤ D₀ →
    32768 * N ^ 2 * (1024 * T * Lam ^ 2 + 1400 * Lam) / (k * Q ^ 2) ≤ Kc →
    (∀ (X R U C : ℝ) (ℓ : ℕ), 1 ≤ X → 1 ≤ R → 1 ≤ U → 1 ≤ C → 1 ≤ ℓ →
      X * R ^ 2 * ℓ * U ≤ Kc → X ≤ C → YoungBound allΘ R ℓ U (N / C) (D₀ / X)) →
    ‖hTot w Q T N ε k B J α t‖ ≤
      (1 + ‖(ε : ℂ) + t * I‖) ^ 4 *
        (((Cd * ((⌊N⌋₊ * ⌊N⌋₊ : ℕ) : ℝ) ^ ε) * (J + 2 : ℕ) *
            (Cs * (B : ℝ) ^ ε * ((k * (⌊N⌋₊ * ⌊N⌋₊) : ℕ) : ℝ) ^ ε) *
            (Nat.clog 2 (⌊N⌋₊ * ⌊N⌋₊) + 2 : ℕ)) *
          (Cn * ((Nat.clog 2 B + 1 : ℕ) : ℝ) * ((((⌊N⌋₊ * ⌊N⌋₊) * k * B : ℕ) : ℝ)) ^ ε *
              ((2 : ℝ) ^ (J + 1)) ^ (3 * ε) * ((k : ℝ) * N) ^ (3 * ε) * Bw *
              (Q ^ 2 * k * T * D₀ / N) +
            (#(allPrim B) : ℝ) * (Kp * (Q * k) * (1 + k * B * B * Q) * B * (k * N ^ 4)) *
              (Cf * T / T ^ n / Lam ^ n) * N ^ 2) * (Cm * N ^ ε)) *
        ∑ x ∈ pairs N, ‖α x‖ ^ 2 := by
  obtain ⟨Cn, Cf, Kp, hCn, hCf, hKp, hbil⟩ := exists_bilin_restInf_le hε hε1 w n
  obtain ⟨Cd, hCd, hd⟩ := card_divisors_le_rpow hε
  obtain ⟨Cs, hCs, hs⟩ := card_smooth_filter_le hε
  obtain ⟨Cm, hCm, hm⟩ := sum_gcd_mult_le hε
  refine ⟨Cn, Cf, Kp, Cd, Cs, Cm, hCn, hCf, hKp, hCd, hCs, hCm, ?_⟩
  intro T Bw hT hB Q k hQ hk α N N₁ N₂ B J t hN hN₁ hN₂ hα hN8 hNN hB1 hJB Lam Kc D₀ hLam hD₀ hKc hΔ
  have hT0 : 0 < T := by linarith
  have hQ0 : 0 < Q := by linarith
  have hN0 : 0 < N := by linarith
  have hBw : 0 ≤ Bw := (w.nonneg 0).trans (hB 0)
  set G : ℕ := ⌊N⌋₊ * ⌊N⌋₊ with hG
  set Ii : ℕ := Nat.clog 2 G with hIi
  set Z := (1 + ‖(ε : ℂ) + t * I‖) ^ 4 with hZ
  have hZ1 : 1 ≤ Z := one_le_pow₀ (by linarith [norm_nonneg ((ε : ℂ) + t * I)])
  set cnt := (Cd * (G : ℝ) ^ ε) * (J + 2 : ℕ) * (Cs * (B : ℝ) ^ ε * ((k * G : ℕ) : ℝ) ^ ε) *
    (Ii + 2 : ℕ) with hcnt
  set En := Cn * ((Nat.clog 2 B + 1 : ℕ) : ℝ) * (((G * k * B : ℕ) : ℝ)) ^ ε *
    ((2 : ℝ) ^ (J + 1)) ^ (3 * ε) * ((k : ℝ) * N) ^ (3 * ε) * Bw * (Q ^ 2 * k * T * D₀ / N) with hEn
  set Ef := (#(allPrim B) : ℝ) * (Kp * (Q * k) * (1 + k * B * B * Q) * B * (k * N ^ 4)) *
    (Cf * T / T ^ n / Lam ^ n) * N ^ 2 with hEf
  have hcnt0 : 0 ≤ cnt := by positivity
  have hEn0 : 0 ≤ En := by
    rw [hEn]; lift T to NNReal using hT0.le; lift Bw to NNReal using hBw
    lift D₀ to NNReal using hD₀; lift N to NNReal using hN0.le; positivity
  have hf0 : 0 ≤ Cf * T / T ^ n / Lam ^ n :=
    div_nonneg (div_nonneg (mul_nonneg hCf hT0.le) (pow_nonneg hT0.le _)) (pow_nonneg hLam.le _)
  have hEf0 : 0 ≤ Ef := by
    rw [hEf]; lift Q to NNReal using hQ0.le; lift N to NNReal using hN0.le
    exact mul_nonneg (mul_nonneg (by positivity) hf0) (by positivity)
  -- each gcd parameter
  have hg : ∀ g₁ ∈ Icc 1 ⌊N⌋₊, ∀ g₂ ∈ Icc 1 ⌊N⌋₊, ∀ e₁ e₂ : ℕ,
      ‖∑ u ∈ pairs (N / (g₁ * g₂)), ∑ v ∈ pairs (N / (g₁ * g₂)),
        redCoeff N α g₁ g₂ e₁ e₂ u * conj (redCoeff N α g₁ g₂ e₁ e₂ v) *
          restInf w Q T ε k B J (g₁ * g₂) (u.1 * v.2) (v.1 * u.2) t‖ ≤
        Z * (cnt * (En + Ef)) *
          ∑ u ∈ pairs (N / (g₁ * g₂)), ‖redCoeff N α g₁ g₂ e₁ e₂ u‖ ^ 2 := by
    intro g₁ hg₁ g₂ hg₂ e₁ e₂
    obtain ⟨hg₁1, hg₁N⟩ := mem_Icc.1 hg₁
    obtain ⟨hg₂1, hg₂N⟩ := mem_Icc.1 hg₂
    have hg₁0 : g₁ ≠ 0 := by omega
    have hg₂0 : g₂ ≠ 0 := by omega
    have hg₁' : (1 : ℝ) ≤ g₁ := by exact_mod_cast hg₁1
    have hg₂' : (1 : ℝ) ≤ g₂ := by exact_mod_cast hg₂1
    set g := g₁ * g₂ with hgdef
    have hgc : (g : ℝ) = (g₁ : ℝ) * g₂ := by rw [hgdef]; push_cast; ring
    have hg1 : 1 ≤ g := Nat.one_le_iff_ne_zero.2 (by positivity)
    have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg1
    have hgG : g ≤ G := Nat.mul_le_mul hg₁N hg₂N
    set N' := N / ((g₁ : ℝ) * g₂) with hN'
    have hN'0 : 0 < N' := by positivity
    have hN'N : N' ≤ N := div_le_self hN0.le (by nlinarith)
    have hgN' : (g : ℝ) * N' = N := by rw [hgc, hN']; field_simp
    have hbox := boxSupp_redCoeff (N := N) hα hg₁0 hg₂0 e₁ e₂
    have h8 : N' ≤ 8 * (N₁ / g₁ * (N₂ / g₂)) := by
      rw [hN', div_le_iff₀ (by positivity)]
      have : 8 * (N₁ / g₁ * (N₂ / g₂)) * (g₁ * g₂) = 8 * (N₁ * N₂) := by field_simp
      linarith
    have hI : (⌊N'⌋₊ : ℝ) * ⌊N'⌋₊ ≤ 2 ^ Ii := by
      have h1 : ⌊N'⌋₊ ≤ ⌊N⌋₊ := Nat.floor_le_floor hN'N
      have h2 : ⌊N'⌋₊ * ⌊N'⌋₊ ≤ 2 ^ Ii :=
        (Nat.mul_le_mul h1 h1).trans (Nat.le_pow_clog (by norm_num) G)
      exact_mod_cast h2
    have hKc' : 32768 * g * (N₁ / g₁ * (N₂ / g₂)) ^ 2 * (1024 * T * Lam ^ 2 + 1400 * Lam) /
        (k * Q ^ 2) ≤ Kc := by
      refine le_trans ?_ hKc
      have hpos : 0 ≤ 1024 * T * Lam ^ 2 + 1400 * Lam := by positivity
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      refine mul_le_mul_of_nonneg_right ?_ hpos
      have e : (g : ℝ) * (N₁ / g₁ * (N₂ / g₂)) ^ 2 = (N₁ * N₂) ^ 2 / g := by
        rw [hgc]; field_simp
      rw [mul_assoc, e]
      have h1 : (N₁ * N₂) ^ 2 / g ≤ (N₁ * N₂) ^ 2 := div_le_self (sq_nonneg _) hg'
      have h2 : (N₁ * N₂) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (by positivity) hNN 2
      linarith
    have hΔg : ∀ (X R U : ℝ) (ℓ : ℕ), 1 ≤ X → 1 ≤ R → 1 ≤ U → 1 ≤ ℓ → X ≤ g →
        X * R ^ 2 * ℓ * U ≤ Kc → YoungBound allΘ R ℓ U N' (D₀ / X) := by
      intro X R U ℓ hX hR hU hℓ hXg hc
      have := hΔ X R U g ℓ hX hR hU hg' hℓ hc hXg
      have hNg : N / (g : ℝ) = N' := by rw [hgc, hN']
      rw [hNg] at this
      exact this
    have hb := hbil T Bw hT hB Q k g hQ hk hg1 (redCoeff N α g₁ g₂ e₁ e₂) N' (N₁ / g₁) (N₂ / g₂)
      B J Ii t hN'0 (by positivity) (by positivity) hbox h8 hI hJB Lam Kc D₀ hLam hD₀ hKc' hΔg
    refine hb.trans ?_
    set S' := ∑ u ∈ pairs N', ‖redCoeff N α g₁ g₂ e₁ e₂ u‖ ^ 2
    have hS' : 0 ≤ S' := sum_nonneg fun _ _ ↦ by positivity
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hS'
    -- the count
    have hc1 : (#g.divisors : ℝ) ≤ Cd * (G : ℝ) ^ ε :=
      (hd g (by omega)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hgG) hε.le) (by linarith))
    have hc2 : (#((Icc 1 B).filter fun r ↦ ∀ p, p.Prime → p ∣ r → p ∣ k * g) : ℝ) ≤
        Cs * (B : ℝ) ^ ε * ((k * G : ℕ) : ℝ) ^ ε :=
      (hs (k * g) B (Nat.mul_ne_zero (by omega) (by omega)) hB1).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.mul_le_mul_left k hgG) hε.le)
        (by positivity))
    have hcount : (#g.divisors : ℝ) * (J + 2 : ℕ) *
        (#((Icc 1 B).filter fun r ↦ ∀ p, p.Prime → p ∣ r → p ∣ k * g) : ℝ) * (Ii + 2 : ℕ) ≤ cnt := by
      rw [hcnt]; gcongr
    -- the size
    have hnear : Cn * ((Nat.clog 2 B + 1 : ℕ) : ℝ) * (((g * k * B : ℕ) : ℝ)) ^ ε *
        ((2 : ℝ) ^ (J + 1)) ^ (3 * ε) * (((k * g : ℕ) : ℝ) * N') ^ (3 * ε) *
        (1 + ‖(ε : ℂ) + t * I‖) ^ 4 * Bw * (Q ^ 2 * k * T * D₀ / (g * N')) ≤ Z * En := by
      have e1 : ((k * g : ℕ) : ℝ) * N' = k * N := by rw [← hgN']; push_cast; ring
      have e2 : (((g * k * B : ℕ) : ℝ)) ^ ε ≤ (((G * k * B : ℕ) : ℝ)) ^ ε :=
        Real.rpow_le_rpow (by positivity)
          (by exact_mod_cast Nat.mul_le_mul_right B (Nat.mul_le_mul_right k hgG)) hε.le
      rw [e1, hgN', hEn, ← hZ]
      have h0 : 0 ≤ Cn * ((Nat.clog 2 B + 1 : ℕ) : ℝ) := by positivity
      have h3 : 0 ≤ ((2 : ℝ) ^ (J + 1)) ^ (3 * ε) * ((k : ℝ) * N) ^ (3 * ε) * Z * Bw *
          (Q ^ 2 * k * T * D₀ / N) := by
        rw [hZ]; lift T to NNReal using hT0.le; lift Bw to NNReal using hBw
        lift D₀ to NNReal using hD₀; lift N to NNReal using hN0.le; positivity
      calc Cn * ((Nat.clog 2 B + 1 : ℕ) : ℝ) * (((g * k * B : ℕ) : ℝ)) ^ ε *
            ((2 : ℝ) ^ (J + 1)) ^ (3 * ε) * ((k : ℝ) * N) ^ (3 * ε) * Z * Bw *
            (Q ^ 2 * k * T * D₀ / N)
          = (Cn * ((Nat.clog 2 B + 1 : ℕ) : ℝ)) * (((g * k * B : ℕ) : ℝ)) ^ ε *
            (((2 : ℝ) ^ (J + 1)) ^ (3 * ε) * ((k : ℝ) * N) ^ (3 * ε) * Z * Bw *
            (Q ^ 2 * k * T * D₀ / N)) := by ring
        _ ≤ (Cn * ((Nat.clog 2 B + 1 : ℕ) : ℝ)) * (((G * k * B : ℕ) : ℝ)) ^ ε *
            (((2 : ℝ) ^ (J + 1)) ^ (3 * ε) * ((k : ℝ) * N) ^ (3 * ε) * Z * Bw *
            (Q ^ 2 * k * T * D₀ / N)) := by gcongr
        _ = _ := by ring
    have hfar : (#(allPrim B) : ℝ) * (Kp * (Q * k) * (1 + k * B * B * Q) * B * (k * g * N' ^ 4)) *
        (Cf * T / T ^ n / Lam ^ n) * (#(pairs N') : ℝ) ≤ Z * Ef := by
      have e1 : (g : ℝ) * N' ^ 4 ≤ N ^ 4 := by
        have : (g : ℝ) * N' ^ 4 = N ^ 4 / g ^ 3 := by rw [← hgN']; field_simp
        rw [this, div_le_iff₀ (by positivity)]
        have : (1 : ℝ) ≤ (g : ℝ) ^ 3 := one_le_pow₀ hg'
        nlinarith [pow_pos hN0 4]
      have e2 : (#(pairs N') : ℝ) ≤ N ^ 2 :=
        (card_pairs_le_sq hN'0.le).trans (pow_le_pow_left₀ hN'0.le hN'N 2)
      have hK0 : 0 ≤ Kp * (Q * k) * (1 + k * B * B * Q) * B := by
        lift Q to NNReal using hQ0.le; positivity
      have e3 : Kp * (Q * k) * (1 + k * B * B * Q) * B * (k * g * N' ^ 4) ≤
          Kp * (Q * k) * (1 + k * B * B * Q) * B * (k * N ^ 4) := by
        have e3' : (k : ℝ) * g * N' ^ 4 ≤ k * N ^ 4 := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left e1 (Nat.cast_nonneg k)
        exact mul_le_mul_of_nonneg_left e3' hK0
      calc _ ≤ (#(allPrim B) : ℝ) * (Kp * (Q * k) * (1 + k * B * B * Q) * B * (k * N ^ 4)) *
            (Cf * T / T ^ n / Lam ^ n) * N ^ 2 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e3
              (by positivity)) hf0) e2 (by positivity)
              (mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hK0 (by positivity))) hf0)
        _ = Ef := by rw [hEf]
        _ ≤ Z * Ef := le_mul_of_one_le_left hEf0 hZ1
    calc _ ≤ cnt * (Z * En + Z * Ef) := by
          refine mul_le_mul hcount (add_le_add hnear hfar) (by positivity) hcnt0
      _ = Z * (cnt * (En + Ef)) := by ring
  rw [hTot_eq_reduced]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ g₁ ∈ Icc 1 ⌊N⌋₊, ‖∑ g₂ ∈ Icc 1 ⌊N⌋₊, ∑ e₁ ∈ Icc 1 ⌊N⌋₊, ∑ e₂ ∈ Icc 1 ⌊N⌋₊,
        (μ e₁ : ℂ) * (μ e₂ : ℂ) * ∑ u ∈ pairs (N / (g₁ * g₂)), ∑ v ∈ pairs (N / (g₁ * g₂)),
          redCoeff N α g₁ g₂ e₁ e₂ u * conj (redCoeff N α g₁ g₂ e₁ e₂ v) *
            restInf w Q T ε k B J (g₁ * g₂) (u.1 * v.2) (v.1 * u.2) t‖
      ≤ ∑ g₁ ∈ Icc 1 ⌊N⌋₊, ∑ g₂ ∈ Icc 1 ⌊N⌋₊, ∑ e₁ ∈ Icc 1 ⌊N⌋₊, ∑ e₂ ∈ Icc 1 ⌊N⌋₊,
          Z * (cnt * (En + Ef)) *
            ∑ x ∈ pairs N, (if g₁ * e₁ ∣ x.1 ∧ g₂ * e₂ ∣ x.2 then ‖α x‖ ^ 2 else 0) := by
        refine sum_le_sum fun g₁ hg₁ ↦ (norm_sum_le _ _).trans (sum_le_sum fun g₂ hg₂ ↦
          (norm_sum_le _ _).trans (sum_le_sum fun e₁ _ ↦ (norm_sum_le _ _).trans
            (sum_le_sum fun e₂ _ ↦ ?_)))
        have hg₁0 : g₁ ≠ 0 := by have := (mem_Icc.1 hg₁).1; omega
        have hg₂0 : g₂ ≠ 0 := by have := (mem_Icc.1 hg₂).1; omega
        rw [norm_mul, ← sum_norm_redCoeff_sq α hg₁0 hg₂0 e₁ e₂]
        have hμ : ‖(μ e₁ : ℂ) * (μ e₂ : ℂ)‖ ≤ 1 := by
          rw [norm_mul, Complex.norm_intCast, Complex.norm_intCast]
          exact mul_le_one₀ (by exact_mod_cast abs_moebius_le_one) (abs_nonneg _)
            (by exact_mod_cast abs_moebius_le_one)
        exact (mul_le_of_le_one_left (norm_nonneg _) hμ).trans (hg g₁ hg₁ g₂ hg₂ e₁ e₂)
    _ = Z * (cnt * (En + Ef)) * ∑ g₁ ∈ Icc 1 ⌊N⌋₊, ∑ g₂ ∈ Icc 1 ⌊N⌋₊, ∑ e₁ ∈ Icc 1 ⌊N⌋₊,
          ∑ e₂ ∈ Icc 1 ⌊N⌋₊,
            ∑ x ∈ pairs N, (if g₁ * e₁ ∣ x.1 ∧ g₂ * e₂ ∣ x.2 then ‖α x‖ ^ 2 else 0) := by
        rw [mul_sum]; refine sum_congr rfl fun g₁ _ ↦ ?_
        rw [mul_sum]; refine sum_congr rfl fun g₂ _ ↦ ?_
        rw [mul_sum]; refine sum_congr rfl fun e₁ _ ↦ ?_
        rw [mul_sum]
    _ ≤ Z * (cnt * (En + Ef)) * (Cm * N ^ ε * ∑ x ∈ pairs N, ‖α x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hm N α hN0.le) (by positivity)
    _ = _ := by ring
