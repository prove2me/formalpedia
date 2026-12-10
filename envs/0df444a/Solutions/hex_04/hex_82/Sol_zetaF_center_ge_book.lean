-- Prove2me | solution 1 for zetaF_center_ge_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-10T01:27:42.370853+00:00
-- url     : https://prove2.me/submissions/65e89756-fa44-408b-a0d7-dd8b1559cece

import Mathlib
import Definitions.hex_ec.hex_c5.Def_Helfgott_ZetaAPI
import Theorems.hex_56.hex_e3.Thm_zetaFacts_rect_gtail_book

open Complex Metric
open scoped Real Topology
open Helfgott

abbrev C1 := zetaFacts_rect_gtail_book

theorem hc2 : (∑' n : ℕ, (1:ℂ) / (n:ℂ) ^ (2:ℂ)) = ((π:ℂ) ^ 2 / 6) := by
  rw [← zeta_eq_tsum_one_div_nat_cpow (s := 2) (by norm_num)]
  exact riemannZeta_two

theorem hR : (∑' n : ℕ, (1:ℝ) / (n:ℝ) ^ 2) = π ^ 2 / 6 := by
  have hcast : ((∑' n : ℕ, (1:ℝ) / (n:ℝ) ^ 2 : ℝ) : ℂ) = ((π:ℂ) ^ 2 / 6) := by
    rw [Complex.ofReal_tsum]
    calc ∑' a : ℕ, ↑((1:ℝ) / (a:ℝ) ^ 2) = ∑' a : ℕ, (1:ℂ) / (a:ℂ) ^ (2:ℂ) := by
          refine tsum_congr fun n => ?_
          push_cast
          rw [Complex.cpow_two]
      _ = ((π:ℂ) ^ 2 / 6) := hc2
  have h2 : ((∑' n : ℕ, (1:ℝ) / (n:ℝ) ^ 2 : ℝ) : ℂ) = ((π ^ 2 / 6 : ℝ) : ℂ) := by
    rw [hcast]; push_cast; ring
  exact Complex.ofReal_inj.mp h2

theorem summable_g : Summable fun n : ℕ => (1:ℝ) / (n:ℝ) ^ 2 :=
  (Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num)

theorem tail_R : (∑' n : ℕ, (1:ℝ) / ((n:ℝ) + 2) ^ 2) = π ^ 2 / 6 - 1 := by
  have hs := summable_g
  have hsh : Summable fun n : ℕ => (1:ℝ) / ((n:ℝ) + 1) ^ 2 := by
    have hcomp := hs.comp_injective Nat.succ_injective
    refine hcomp.congr fun n => ?_
    simp [Nat.cast_add, Nat.cast_one]
  have h1 : (∑' n : ℕ, (1:ℝ) / (n:ℝ) ^ 2) = (∑' n : ℕ, (1:ℝ) / ((n:ℝ) + 1) ^ 2) := by
    have h := hs.tsum_eq_zero_add
    simpa using h
  have h2 : (∑' n : ℕ, (1:ℝ) / ((n:ℝ) + 1) ^ 2) =
      1 + (∑' n : ℕ, (1:ℝ) / ((n:ℝ) + 1 + 1) ^ 2) := by
    have h := hsh.tsum_eq_zero_add
    simpa using h
  have htail : (∑' n : ℕ, (1:ℝ) / ((n:ℝ) + 1 + 1) ^ 2) =
      (∑' n : ℕ, (1:ℝ) / ((n:ℝ) + 2) ^ 2) := by
    refine tsum_congr fun n => ?_
    rw [show ((n:ℝ) + 1 + 1) = ((n:ℝ) + 2) by ring]
  have key : π ^ 2 / 6 = 1 + (∑' n : ℕ, (1:ℝ) / ((n:ℝ) + 2) ^ 2) := by
    rw [← hR, h1, h2, htail]
  linarith

theorem tail_R1 : (∑' n : ℕ, (1:ℝ) / ((n:ℝ) + 1 + 1) ^ 2) = π ^ 2 / 6 - 1 := by
  have h : (∑' n : ℕ, (1:ℝ) / ((n:ℝ) + 1 + 1) ^ 2) =
      (∑' n : ℕ, (1:ℝ) / ((n:ℝ) + 2) ^ 2) := by
    refine tsum_congr fun n => ?_
    rw [show ((n:ℝ) + 1 + 1) = ((n:ℝ) + 2) by ring]
  rw [h, tail_R]

theorem tail_R2 : (∑' n : ℕ, (1:ℝ) / ((n + 2 : ℕ):ℝ) ^ 2) = π ^ 2 / 6 - 1 := by
  have h : (∑' n : ℕ, (1:ℝ) / ((n + 2 : ℕ):ℝ) ^ 2) =
      (∑' n : ℕ, (1:ℝ) / ((n:ℝ) + 2) ^ 2) := by
    refine tsum_congr fun n => ?_
    simp [Nat.cast_add]
  rw [h, tail_R]

theorem norm_inv_cpow2 {n : ℕ} {s : ℂ} (hs : s.re = 2) :
    ‖(1:ℂ)/(n:ℂ) ^ s‖ = (1:ℝ)/(n:ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    have hs0 : s ≠ 0 := by intro hh; rw [hh] at hs; simp at hs
    simp [Complex.zero_cpow hs0]
  · have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast h
    have hcast : (n:ℂ) = ((n:ℝ):ℂ) := by push_cast; ring
    rw [hcast, norm_div, norm_one,
      Complex.norm_cpow_eq_rpow_re_of_pos hn s, hs]
    norm_num

theorem norm_zeta_two_ge_l {s : ℂ} (hs : s.re = 2) : 0.355 ≤ ‖riemannZeta s‖ := by
  have h1 : 1 < s.re := by rw [hs]; norm_num
  have hs0 : s ≠ 0 := by intro hh; rw [hh] at hs; simp at hs
  have hnorm : Summable fun n : ℕ => ‖(1:ℂ)/(n:ℂ) ^ s‖ :=
    summable_g.congr fun n => (norm_inv_cpow2 hs).symm
  have hsc : Summable fun n : ℕ => (1:ℂ)/(n:ℂ) ^ s := hnorm.of_norm
  have hsplit := hsc.sum_add_tsum_nat_add 2
  have hsum2 : (∑ i ∈ Finset.range 2, (1:ℂ)/((i:ℕ):ℂ) ^ s) = 1 := by
    simp [Finset.sum_range_succ, Complex.zero_cpow hs0]
  set t : ℂ := ∑' n : ℕ, (1:ℂ)/((n + 2 : ℕ):ℂ) ^ s with ht
  have hval : (∑' n : ℕ, (1:ℂ)/(n:ℂ) ^ s) = 1 + t := by
    rw [← hsplit, hsum2]
  have htailn : Summable fun n : ℕ => ‖(1:ℂ)/((n + 2 : ℕ):ℂ) ^ s‖ := by
    have hs2 := summable_g.comp_injective (fun a b h => Nat.add_right_cancel h : Function.Injective fun n : ℕ => n + 2)
    refine hs2.congr fun n => ?_
    simpa [Nat.cast_add] using (norm_inv_cpow2 (n := n + 2) hs).symm
  have htailv : (∑' n : ℕ, ‖(1:ℂ)/((n + 2 : ℕ):ℂ) ^ s‖) =
      (∑' n : ℕ, (1:ℝ)/((n + 2 : ℕ):ℝ) ^ 2) :=
    tsum_congr fun n => norm_inv_cpow2 hs
  have htb : ‖t‖ ≤ π ^ 2 / 6 - 1 := by
    refine (norm_tsum_le_tsum_norm htailn).trans ?_
    rw [htailv, tail_R2]
  have hbig : ‖(1:ℂ) + t‖ ≥ 1 - (π ^ 2 / 6 - 1) := by
    have hle : ‖(1:ℂ)‖ ≤ ‖(1:ℂ) + t‖ + ‖t‖ := by
      have := norm_add_le ((1:ℂ) + t) (-t)
      simpa using this
    rw [norm_one] at hle
    linarith
  have hnum : 0.355 ≤ 1 - (π ^ 2 / 6 - 1) := by
    have hpi := Real.pi_lt_d4
    nlinarith [Real.pi_pos]
  calc 0.355 ≤ 1 - (π ^ 2 / 6 - 1) := hnum
    _ ≤ ‖(1:ℂ) + t‖ := hbig
    _ = ‖riemannZeta s‖ := by
        rw [zeta_eq_tsum_one_div_nat_cpow h1, hval]

theorem zetaF_center_ge_l (T : ℝ) : 0.355 ≤ ‖zetaF (2 + T * I)‖ := by
  have hne : (2 : ℂ) + T * I ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this
  rw [C1.1.2.2.2.2.2 (2 + T * I) hne, norm_mul]
  have h1 : 1 ≤ ‖(2 : ℂ) + T * I - 1‖ := by
    have := Complex.abs_re_le_norm ((2 : ℂ) + T * I - 1)
    simp at this
    norm_num at this
    linarith
  have h2 := norm_zeta_two_ge_l (s := 2 + T * I) (by simp)
  have hpos := norm_nonneg (riemannZeta (2 + T * I))
  nlinarith

theorem solution : ∀ T : ℝ, 0.355 ≤ ‖zetaF (2 + T * I)‖ := by
  intro T
  exact zetaF_center_ge_l T
