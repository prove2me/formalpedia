-- Prove2me | solution 1 for Helfgott.pointwise_637_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-12T04:22:09.640293+00:00
-- url     : https://prove2.me/submissions/d4e6169b-63b1-4437-bc27-1c87d786dffe
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_16.hex_1e.Def_V2T40b_TIITotalGen
import Definitions.hex_63.hex_4c.Def_V2T33_TIIDefs2
import Definitions.hex_95.hex_d3.Def_V2T37b_G637Integral
import Theorems.hex_52.hex_e5.Thm_Helfgott_sum_log_sq_primes_le_book
import Theorems.hex_43.hex_e5.Thm_Helfgott_S1_bound_book
import Theorems.hex_07.hex_82.Thm_Helfgott_S2_le_637_book
import Theorems.hex_ab.hex_0b.Thm_WeakGoldbach_platt_grh_verification
import Theorems.hex_39.hex_15.Thm_Helfgott_ramare_moebius_book
import Theorems.hex_7d.hex_8c.Thm_Helfgott_sum_vonMangoldt_nonprime_lt_book

set_option maxHeartbeats 2000000

open Real Finset MeasureTheory
open ArithmeticFunction (vonMangoldt moebius)
open TernaryGoldbach.Helfgott

instance logSqInputsPw : TernaryGoldbach.MinorArcs.LogSqInputs :=
  ⟨fun {y} hy => Helfgott.sum_log_sq_primes_le_book hy⟩

namespace TernaryGoldbach.MinorArcs

instance nprInputsPw : TernaryGoldbach.MinorArcs.NPRInputs :=
  ⟨fun {y} hy => Helfgott.sum_vonMangoldt_nonprime_lt_book hy⟩

instance s1InputsPw : TernaryGoldbach.MinorArcs.S1Inputs :=
  ⟨fun {x U W} hx hW hU => Helfgott.S1_bound_book hx hW hU⟩

theorem prop_5_2_4_e {α x Q U' W' W : ℝ} {a k : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hcop : IsCoprime a (q : ℤ)) (hα : |2 * α - a / q - k| ≤ 1 / (q * Q)) (hx : 0 < x)
    (hqW : 2 * q < W) (hQW : 3.5 * W ≤ Q) (hW : 50000 ≤ W) (hW'W : W / 2 ≤ W') (hWW : W' ≤ W)
    (hU' : x / (2 * W) ≤ U') :
    S2 α x U' W' W ≤ (x / (4 * Nat.totient q * Real.log (W / (2 * q))) +
      q / Nat.totient q * (W / Real.log (W / (2 * q)))) * logSqSum W' W :=
  Helfgott.S2_le_637_book hq hcop hα hx hqW hQW hW hW'W hWW hU'

end TernaryGoldbach.MinorArcs

open TernaryGoldbach.MinorArcs

theorem solution {α x Q : ℝ} {a k : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hα : |2 * α - a / q - k| ≤ 1 / (q * Q)) (hx : 0 < x) {U V : ℕ} (hU : 1 ≤ U)
    (hV : (2000000 : ℝ) ≤ V) (hQ : 3.5 * (x / U) ≤ Q) (hqV : 2 * rexp 1 * q ≤ V) {β : ℝ} (hβ : 0 < β)
    {W : ℝ} (hW : W ∈ Set.Icc (V : ℝ) (x / U)) :
    √(S1 x U W) * (√(S2 α x (max U (x / (2 * W))) (max V (W / 2)) W) +
      √((x / (2 * W) + 1) * (1.4262 ^ 2 * W))) ≤ W * G637 x U V q β W := by
  haveI : Fact TernaryGoldbach.PlattGRH := ⟨WeakGoldbach.platt_grh_verification⟩
  haveI : Fact TernaryGoldbach.RamareMoebius := ⟨Helfgott.ramare_moebius_book⟩
  obtain ⟨hVW, hWx⟩ := hW
  have hU1 : (1 : ℝ) ≤ U := by exact_mod_cast hU
  have hU0 : (0 : ℝ) < U := by linarith
  have hW0 : 0 < W := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 hq
  have he : (2 : ℝ) < rexp 1 := by have := Real.add_one_lt_exp (one_ne_zero (α := ℝ)); linarith
  have h2qW : 2 * (q : ℝ) * rexp 1 ≤ W := by linarith
  have hL1 : 1 ≤ Real.log (W / (2 * q)) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ (by positivity)]; linarith
  set L := Real.log (W / (2 * q))
  have hlogW : Real.log W = L + Real.log (2 * q) := by
    simp only [L]; rw [Real.log_div hW0.ne' (by positivity)]; ring
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hl2q : 0 < Real.log (2 * q) := Real.log_pos (by linarith)
  -- `S₁ ≤ (x/W) h`, `0 ≤ h ≤ κ₁`.
  set h := H2 (x / (W * U)) + zeta3 * √(x / W) / U
  have hS1 : S1 x U W ≤ x / W * h := by
    refine (S1_bound hx hW0 hU1).trans (le_of_eq ?_)
    simp only [h, zeta3]
    rw [rpow_three_halves _ hx.le, rpow_three_halves _ hW0.le, Real.sqrt_div' _ hW0.le]
    have : 0 < √W := Real.sqrt_pos.2 hW0
    field_simp
  have hh0 : 0 ≤ h := by
    have := H2_nonneg (x / (W * U)); have := zeta3_nonneg; positivity
  have hhk : h ≤ kap1 x U V := by
    simp only [h, kap1]
    have h1 := H2_le (x / (W * U))
    have h2 : √(x / W) ≤ √(x / V) := Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_left hx.le (by linarith) hVW)
    have := zeta3_nonneg
    have : zeta3 * √(x / W) / U ≤ zeta3 * √(x / V) / U := by gcongr
    linarith
  -- `S₂ ≤ P + R`.
  have hW'1 : W / 2 ≤ max (V : ℝ) (W / 2) := le_max_right _ _
  have hW'2 : max (V : ℝ) (W / 2) ≤ W := max_le hVW (by linarith)
  have hS2 := prop_5_2_4_e hq hcop hα hx (by nlinarith) (by linarith) (by linarith) hW'1 hW'2
    (le_max_right _ _) (U' := max (U : ℝ) (x / (2 * W)))
  have hlog := logSqSum_le_half (by linarith) hW'1 (W := W)
  set P := x / (4 * Nat.totient q * L) * (1 / 2 * W * Real.log W)
  set R := q / Nat.totient q * (W / L) * (1 / 2 * W * Real.log W)
  have hlW : 0 ≤ Real.log W := by linarith
  have hP0 : 0 ≤ P := by positivity
  have hR0 : 0 ≤ R := by positivity
  have hS2' : S2 α x (max U (x / (2 * W))) (max V (W / 2)) W ≤ P + R := by
    refine hS2.trans ?_
    simp only [P, R]
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_left hlog (by positivity)
  set κ := kap1 x U V
  have hκ0 : 0 ≤ κ := hh0.trans hhk
  set a := √(x / W * h)
  set S3 := (x / (2 * W) + 1) * (1.4262 ^ 2 * W)
  have hsqrt_add : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → √(u + v) ≤ √u + √v := fun u v hu hv => by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv, Real.sqrt_nonneg u, Real.sqrt_nonneg v,
      mul_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v)]
  have hL0 : 0 < L := by linarith
  have hsW : 0 < √W := Real.sqrt_pos.2 hW0
  have hsL : 0 < √L := Real.sqrt_pos.2 hL0
  -- T1: the main term, by AM-GM.
  have T1 : a * √P ≤ x / √(8 * Nat.totient q) *
      ((β * (1 + Real.log (2 * q) / L) + h / β) / 2) := by
    have e1 : x / W * h * P = (x / √(8 * Nat.totient q)) ^ 2 *
        ((β * (1 + Real.log (2 * q) / L)) * (h / β)) := by
      simp only [P]
      rw [div_pow, Real.sq_sqrt (by positivity), hlogW]
      field_simp; ring
    rw [← Real.sqrt_mul (by positivity), e1, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
    gcongr
    exact TernaryGoldbach.MinorArcs.sqrt_le_amgm (by positivity) (by positivity)
  -- T2.
  have T2 : a * √R ≤ √(κ * q * x / (2 * Nat.totient q)) * √W *
      (1 + √(Real.log (2 * q)) / √L) := by
    have ha : a ≤ √(κ * x / W) := Real.sqrt_le_sqrt (by
      rw [show κ * x / W = x / W * κ by ring]; exact mul_le_mul_of_nonneg_left hhk (by positivity))
    have e2 : κ * x / W * R = κ * q * x / (2 * Nat.totient q) * (W * (1 + Real.log (2 * q) / L)) := by
      simp only [R]; rw [hlogW]; field_simp
    calc a * √R ≤ √(κ * x / W) * √R := mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _)
      _ = √(κ * q * x / (2 * Nat.totient q)) * √W * √(1 + Real.log (2 * q) / L) := by
          rw [← Real.sqrt_mul (by positivity), e2, Real.sqrt_mul (by positivity),
            Real.sqrt_mul hW0.le]; ring
      _ ≤ _ := by
          gcongr
          refine (TernaryGoldbach.MinorArcs.sqrt_one_add_le (by positivity)).trans (le_of_eq ?_)
          rw [Real.sqrt_div' _ hL0.le]
  -- T3.
  have T3 : a * √S3 ≤ 1.4262 * x * √(κ * (1 / 2 + 1 / U)) / √W := by
    have ha : a ≤ √(κ * x / W) := Real.sqrt_le_sqrt (by
      rw [show κ * x / W = x / W * κ by ring]; exact mul_le_mul_of_nonneg_left hhk (by positivity))
    have hS3 : κ * x / W * S3 ≤ (1.4262 * x * √(κ * (1 / 2 + 1 / U)) / √W) ^ 2 := by
      have hl : κ * x / W * S3 = 1.4262 ^ 2 * κ * x * (x / 2 + W) / W := by
        simp only [S3]; field_simp
      rw [hl, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hW0.le]
      apply div_le_div_of_nonneg_right _ hW0.le
      have hWU : W ≤ x * (1 / U) := by rw [mul_one_div]; exact hWx
      have h1 : κ * x * W ≤ κ * x * (x * (1 / U)) := mul_le_mul_of_nonneg_left hWU (by positivity)
      nlinarith
    calc a * √S3 ≤ √(κ * x / W) * √S3 := mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _)
      _ = √(κ * x / W * S3) := (Real.sqrt_mul (by positivity) _).symm
      _ ≤ _ := Real.sqrt_le_left (by positivity) |>.2 hS3
  -- Assemble.
  have hS1' : √(S1 x U W) ≤ a := Real.sqrt_le_sqrt hS1
  have hS2'' : √(S2 α x (max U (x / (2 * W))) (max V (W / 2)) W) ≤ √P + √R :=
    (Real.sqrt_le_sqrt hS2').trans (hsqrt_add P R hP0 hR0)
  have hfin : W * G637 x U V q β W = x / √(8 * Nat.totient q) *
      ((β * (1 + Real.log (2 * q) / L) + h / β) / 2) +
      √(κ * q * x / (2 * Nat.totient q)) * √W * (1 + √(Real.log (2 * q)) / √L) +
      1.4262 * x * √(κ * (1 / 2 + 1 / U)) / √W := by
    simp only [G637, h, κ, L]
    rw [Real.sqrt_div' _ hW0.le]
    have h8 : 0 < √(8 * (Nat.totient q : ℝ)) := Real.sqrt_pos.2 (by positivity)
    generalize √(8 * (Nat.totient q : ℝ)) = s8 at *
    generalize √(kap1 x U V * q * x / (2 * Nat.totient q)) = s3 at *
    generalize √(kap1 x U V * (1 / 2 + 1 / U)) = s4 at *
    generalize √(Real.log (W / (2 * q))) = sL at *
    generalize H2 (x / (W * U)) = HH at *
    field_simp
    ring
  rw [hfin]
  calc √(S1 x U W) * (√(S2 α x (max U (x / (2 * W))) (max V (W / 2)) W) + √S3)
      ≤ a * (√P + √R + √S3) := by
        gcongr
    _ = a * √P + a * √R + a * √S3 := by ring
    _ ≤ _ := by linarith
