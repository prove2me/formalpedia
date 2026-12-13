-- Prove2me | solution 1 for ThreePrimes.R_lower_of_PNT
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:35:50.81191+00:00
-- url     : https://prove2.me/submissions/b37d814c-2e5f-4fc4-870f-a20aef390c55

import Mathlib
import Definitions.hex_80.hex_f8.Def_TP_ThreePrimes_Assembly
import Definitions.hex_c5.hex_56.Def_TP_ThreePrimes_PsiBounds
import Definitions.hex_94.hex_fc.Def_TP_ThreePrimes_Reduction
import Theorems.hex_24.hex_60.Thm_ThreePrimes_gDiv_mul_moebius_eq_ram
import Theorems.hex_d7.hex_45.Thm_ThreePrimes_half_le_sum_sF
import Theorems.hex_b9.hex_05.Thm_ThreePrimes_M_R_ge
import Theorems.hex_d1.hex_ba.Thm_ThreePrimes_exists_norm_S_sub_major_le
import Theorems.hex_ef.hex_62.Thm_ThreePrimes_norm_S_minor_le
import Theorems.hex_b7.hex_21.Thm_ThreePrimes_norm_major_le
import Theorems.hex_00.hex_2d.Thm_ThreePrimes_K3_ge_sq
import Theorems.hex_4f.hex_e7.Thm_ThreePrimes_err_minor_le
import Theorems.hex_4e.hex_b2.Thm_ThreePrimes_err_major_le

section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace ThreePrimes

theorem invTot3_apply (n : ℕ) : invTot3 n = ((n.totient : ℝ) ^ 3)⁻¹ := rfl

theorem sF_apply (N q : ℕ) :
    sF N q = (μ q : ℝ) * (gDiv N * (μ : ArithmeticFunction ℝ)) q * ((q.totient : ℝ) ^ 3)⁻¹ := by
  simp [sF, pmul_apply, invTot3_apply]

theorem moebius_cube (q : ℕ) : (μ q : ℝ) ^ 3 = μ q := by
  by_cases h : μ q = 0
  · simp [h]
  · rcases moebius_ne_zero_iff_eq_or.1 h with h | h <;> norm_num [h]

/-- The summand in complex form. -/
theorem term_eq_sF {q : ℕ} (hq : 0 < q) (N : ℕ) :
    (((μ q : ℤ) : ℂ) / q.totient) ^ 3 * ram q (-(N : ℤ)) = (sF N q : ℂ) := by
  rw [sF_apply, ← gDiv_mul_moebius_eq_ram hq, div_pow]
  have h3 : ((μ q : ℤ) : ℂ) ^ 3 = ((μ q : ℤ) : ℂ) := by
    exact_mod_cast congrArg (fun x : ℝ ↦ (x : ℂ)) (moebius_cube q)
  rw [h3]
  push_cast
  ring

/-- **The singular series**, complex form: for odd `N` and `P ≥ 256`,
`Re ∑_{q ≤ P} (μ(q)/φ(q))³ c_q(−N) ≥ 1/2`. -/
theorem re_singular_ge {N : ℕ} (hN : Odd N) {P : ℕ} (hP : 256 ≤ P) :
    1 / 2 ≤ (∑ q ∈ Icc 1 P, (((μ q : ℤ) : ℂ) / q.totient) ^ 3 * ram q (-(N : ℤ))).re := by
  rw [sum_congr rfl fun q hq ↦ term_eq_sF (mem_Icc.1 hq).1 N, ← Complex.ofReal_sum,
    Complex.ofReal_re]
  exact half_le_sum_sF hN hP

end ThreePrimes
end

section
open Finset ArithmeticFunction Filter Asymptotics

namespace ThreePrimes

theorem vonMangoldt_le_log_of_le {n N : ℕ} (hn : n ≤ N) : Λ n ≤ Real.log N := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp only [ArithmeticFunction.map_zero]
    exact Real.log_natCast_nonneg N
  · exact vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hn))

end ThreePrimes
end

section
open Finset ArithmeticFunction ElliottHalberstam Filter
open scoped ArithmeticFunction.Moebius Classical

namespace ThreePrimes

end ThreePrimes

namespace ThreePrimes

theorem Λ2_le (N : ℕ) : Lambda2 N ≤ N * Real.log N ^ 2 := by
  unfold Lambda2
  calc ∑ n ∈ Icc 1 N, Λ n ^ 2 ≤ ∑ n ∈ Icc 1 N, Real.log N ^ 2 :=
        sum_le_sum fun n hn ↦ pow_le_pow_left₀ vonMangoldt_nonneg
          (vonMangoldt_le_log_of_le (mem_Icc.1 hn).2) 2
    _ = N * Real.log N ^ 2 := by simp

end ThreePrimes

namespace ThreePrimes

/-- Error term 3 (tails of the model sums) is at most `M N²/192`. -/
theorem err_tail_le {P n m : ℝ} (hP : 96 ≤ P) (hn : 0 < n) (hm : 0 < m) :
    P ^ 2 * (n / (2 * P ^ 3) * (m * n)) ≤ m * n ^ 2 / 192 := by
  have hP0 : 0 < P := by linarith
  rw [show P ^ 2 * (n / (2 * P ^ 3) * (m * n)) = m * n ^ 2 / (2 * P) by field_simp]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have : 0 ≤ m * n ^ 2 := by positivity
  nlinarith

end ThreePrimes
end

open Finset ArithmeticFunction ElliottHalberstam Filter
open scoped ArithmeticFunction.Moebius Classical
open ThreePrimes
set_option maxHeartbeats 1000000 in
theorem solution (hPNT : PNTStatement) :
    ∃ c > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, Odd N → c * (N : ℝ) ^ 2 ≤ R N := by
  obtain ⟨C, hC, N₁, hmajC⟩ := exists_norm_S_sub_major_le hPNT (A := 80) (by norm_num)
  set K : ℝ := 24 * 384 * C * 2 ^ 80 with hK
  set B : ℝ := 100000 + K with hB
  have hK0 : 0 < K := by positivity
  have ev1 : ∀ᶠ N : ℕ in atTop, B ≤ Real.log N :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop B
  have ev2 : ∀ᶠ N : ℕ in atTop, 1152 * 2 ^ 60 * Real.log N ^ 60 ≤ N := by
    have ho := isLittleO_log_rpow_rpow_atTop (r := (60 : ℝ)) (s := 1) (by norm_num)
    have hb := ho.def (c := 1 / (1152 * 2 ^ 60)) (by positivity)
    have hb' := tendsto_natCast_atTop_atTop.eventually hb
    filter_upwards [hb', eventually_ge_atTop 1] with N hN hN1
    have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hlog : 0 ≤ Real.log N := Real.log_nonneg hN0
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      Real.rpow_one, show Real.log N ^ (60 : ℝ) = Real.log N ^ (60 : ℕ) by
        rw [← Real.rpow_natCast]; norm_num] at hN
    have : (1152 * 2 ^ 60 : ℝ) * (1 / (1152 * 2 ^ 60) * N) = N := by field_simp
    nlinarith
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (ev1.and ev2)
  refine ⟨1 / 64, by norm_num, max (max N₁ N₂) 12, fun N hN hodd ↦ ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN)
  have hN2 : N₂ ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN)
  have hN12 : 12 ≤ N := le_trans (le_max_right _ _) hN
  obtain ⟨hlogB, hpoly⟩ := hN₂ N hN2
  have hmaj := hmajC N hN1
  -- the size parameters
  have hn0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hrp : Real.log N ^ (80 : ℝ) = Real.log N ^ (80 : ℕ) := by
    rw [← Real.rpow_natCast]; norm_num
  have hlam_eq : 1 + Real.log (2 * N) = 1 + Real.log 2 + Real.log N := by
    rw [Real.log_mul (by norm_num) hn0.ne']; ring
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hlog2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set ℓ := Real.log N with hℓ
  set lam := 1 + Real.log (2 * N) with hlam
  have hB1 : (100000 : ℝ) ≤ B := by linarith
  have hℓlam : ℓ ≤ lam := by linarith
  have hlam2ℓ : lam ≤ 2 * ℓ := by linarith
  have hlamB : B ≤ lam := by linarith
  have hlam1 : 1 ≤ lam := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hlam0 : 0 < lam := by linarith
  -- `P = ⌊λ¹²⌋`
  set P : ℕ := ⌊lam ^ 12⌋₊ with hPdef
  have hl12 : (512 : ℝ) ≤ lam ^ 12 := by
    have : lam ≤ lam ^ 12 := le_self_pow₀ hlam1 (by norm_num)
    linarith
  have hPle : (P : ℝ) ≤ lam ^ 12 := Nat.floor_le (by positivity)
  have hPge : lam ^ 12 / 2 ≤ P := by
    have := Nat.lt_floor_add_one (lam ^ 12)
    linarith
  have hP256r : (256 : ℝ) ≤ P := by linarith
  have hP256 : 256 ≤ P := by exact_mod_cast hP256r
  have hP2 : 2 ≤ P := by omega
  have hP1 : 1 ≤ P := by omega
  have hPr0 : (0 : ℝ) < P := by linarith
  -- `2P⁵ < N`
  have hlam60 : lam ^ 60 ≤ 2 ^ 60 * ℓ ^ 60 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hlam0.le hlam2ℓ 60
  have hP60 : (P : ℝ) ^ 5 ≤ lam ^ 60 := by
    calc (P : ℝ) ^ 5 ≤ (lam ^ 12) ^ 5 := pow_le_pow_left₀ hPr0.le hPle 5
      _ = lam ^ 60 := by rw [← pow_mul]
  have hpoly' : 1152 * lam ^ 60 ≤ N := by linarith
  have hPN : 2 * P ^ 5 < N := by
    have : (2 : ℝ) * (P : ℝ) ^ 5 < N := by
      have : 0 < lam ^ 60 := by positivity
      linarith
    exact_mod_cast this
  have hLP : 2 * P ^ 3 * P ^ 2 < N := by
    have : 2 * P ^ 3 * P ^ 2 = 2 * P ^ 5 := by ring
    omega
  -- the minor and major arc bounds
  set M := 2 * N + 1 with hMdef
  set Smax : ℝ := 173 * lam ^ 3 * N / Real.sqrt P with hSmax
  set E : ℝ := C * N / Real.log N ^ (80 : ℝ) with hEdef
  set δ : ℝ := P * (E * (1 + 2 * Real.pi * ((P ^ 3 : ℕ) : ℝ))) + P * Real.log N with hδdef
  have hS0 : 0 ≤ Smax := by positivity
  have hE0 : 0 ≤ E := by rw [hEdef, hrp]; positivity
  have hδ0 : 0 ≤ δ := by
    have := Real.pi_pos
    positivity
  have hmin : ∀ j ∈ minor M N (P ^ 3) P, ‖S N (j / M)‖ ≤ Smax := fun j hj ↦
    norm_S_minor_le hP2 hPN hj
  have hmaj' : ∀ x ∈ arcIdx P, ∀ j ∈ arc M N (P ^ 3) x,
      ‖S N (j / M) - cq x.1 * T N (j / M - x.2 / x.1)‖ ≤ δ := fun x hx j hj ↦
    norm_major_le (by omega) hmaj hC.le hx hj
  have hcore := M_R_ge (M := M) (by omega) hP1 hLP (Nat.one_le_pow _ _ (by omega)) hS0 hδ0
    hmin hmaj'
  -- singular series, `K₃` and `∑ Λ²`
  have hsing : 1 / 2 ≤ (∑ q ∈ Icc 1 P, cq q ^ 3 * ram q (-(N : ℤ))).re :=
    re_singular_ge hodd hP256
  have hK3 := K3_ge_sq N (by omega)
  have hΛ2 : Lambda2 N ≤ N * lam ^ 2 := (Λ2_le N).trans (by gcongr)
  have hm0 : (0 : ℝ) < (M : ℝ) := by positivity
  -- the error terms
  have hδle : δ ≤ 8 * (C * N / ℓ ^ 80) * (P : ℝ) ^ 4 + P * lam := by
    have hP3 : (1 : ℝ) ≤ ((P ^ 3 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
    have hL8 : 1 + 2 * Real.pi * ((P ^ 3 : ℕ) : ℝ) ≤ 8 * (P : ℝ) ^ 3 := by
      have hpi : 2 * Real.pi ≤ 7 := by have := Real.pi_lt_d2; linarith
      push_cast at hP3 ⊢
      have : 2 * Real.pi * (P : ℝ) ^ 3 ≤ 7 * (P : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right hpi (by positivity)
      linarith
    have h1 : (P : ℝ) * (E * (1 + 2 * Real.pi * ((P ^ 3 : ℕ) : ℝ))) ≤ P * (E * (8 * P ^ 3)) := by
      gcongr
    have h2 : (P : ℝ) * Real.log N ≤ P * lam := by gcongr
    rw [hEdef, hrp] at h1
    calc δ = (P : ℝ) * (C * N / ℓ ^ 80 * (1 + 2 * Real.pi * ((P ^ 3 : ℕ) : ℝ))) +
          P * Real.log N := by rw [hδdef, hEdef, hrp]
      _ ≤ P * (C * N / ℓ ^ 80 * (8 * P ^ 3)) + P * lam := add_le_add h1 h2
      _ = 8 * (C * N / ℓ ^ 80) * (P : ℝ) ^ 4 + P * lam := by ring
  have hK6 : 24 * 384 * C * 2 ^ 80 ≤ lam ^ 6 := by
    have : lam ≤ lam ^ 6 := le_self_pow₀ hlam1 (by norm_num)
    linarith
  have hT1 := err_minor_le (m := (M : ℝ)) (by linarith) hPge hn0 hm0 hΛ2
  have hT2 := err_major_le (m := (M : ℝ)) hlam1 hlam2ℓ hPr0 hPle hC.le hK6 hpoly' hn0 hm0 hΛ2
    hδ0 hδle
  have hT3 := err_tail_le (m := (M : ℝ)) (n := (N : ℝ)) (by linarith : (96 : ℝ) ≤ P) hn0 hm0
  -- the main term
  have hmain : (M : ℝ) * (N : ℝ) ^ 2 / 32 ≤
      M * K3 N * (∑ q ∈ Icc 1 P, cq q ^ 3 * ram q (-(N : ℤ))).re := by
    have hK30 : 0 ≤ K3 N := le_trans (by positivity) hK3
    calc (M : ℝ) * (N : ℝ) ^ 2 / 32 = M * ((N : ℝ) ^ 2 / 16) * (1 / 2) := by ring
      _ ≤ M * K3 N * (1 / 2) := by gcongr
      _ ≤ M * K3 N * (∑ q ∈ Icc 1 P, cq q ^ 3 * ram q (-(N : ℤ))).re := by gcongr
  have hT3' : (P : ℝ) ^ 2 * ((N : ℝ) / (2 * ((P ^ 3 : ℕ) : ℝ)) * (M * N)) ≤
      (M : ℝ) * (N : ℝ) ^ 2 / 192 := by
    push_cast; exact hT3
  have hfinal : (M : ℝ) * ((N : ℝ) ^ 2 / 64) ≤ M * R N := by linarith
  have := le_of_mul_le_mul_left hfinal hm0
  linarith
