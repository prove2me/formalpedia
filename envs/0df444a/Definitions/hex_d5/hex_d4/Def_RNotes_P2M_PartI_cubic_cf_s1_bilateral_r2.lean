-- Prove2me | Definitions.hex_d5.hex_d4.Def_RNotes_P2M_PartI_cubic_cf_s1_bilateral_r2
-- name    : RNotes_P2M_PartI_cubic_cf_s1_bilateral_r2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T01:30:00.850127+00:00
-- url     : https://prove2.me/theorems/d5d4de21-0b63-59a3-9a78-706c3246c10f
-- title:
--   Lost Notebook formalization support module P2M.PartI.cubic_cf_s1_bilateral
-- statement:
--   Support module `RNotes.P2M.PartI.cubic_cf_s1_bilateral` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.cubic_cf_s1_bilateral of the rnote repository at 702b352d.

import Definitions.hex_25.hex_6b.Def_RNotes_P2M_PartI_cubic_cf_s1lim_r2
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

set_option maxHeartbeats 1000000

open Filter Topology
open scoped BigOperators

namespace RamanujanLostNotebook.PartI

noncomputable section

/-- Lemma 46: the unilateral sum equals the bilateral sum. -/
theorem S1_unilateral_eq_bilateral (q : ℂ) (hq : q ≠ 0) (hq1 : ‖q‖ < 1) :
    (∑' n : ℕ, (-1:ℂ)^n * q^(3*n*n+2*n) * (1 - q^(2*n+1)))
    = ∑' n : ℤ, (-1:ℂ)^n * q^(3*n*n+2*n) := by
  let f : ℤ → ℂ := fun k => (-1:ℂ)^k * q^(3*k*k+2*k)
  have hf_nat : ∀ n : ℕ, f (n:ℤ) = (-1:ℂ)^n * q^(3*n*n+2*n) := by
    intro n
    simp only [f]
    have hcast : 3*(n:ℤ)*(n:ℤ) + 2*(n:ℤ) = ((3*n*n+2*n : ℕ) : ℤ) := by push_cast; ring
    rw [hcast, zpow_natCast, zpow_natCast]
  have hf_neg : ∀ n : ℕ, f (-(n+1)) = -((-1:ℂ)^n * q^(3*n*n+4*n+1)) := by
    intro n
    simp only [f]
    have hcast : 3*(-((n:ℤ)+1))*(-((n:ℤ)+1)) + 2*(-((n:ℤ)+1)) =
        ((3*n*n+4*n+1 : ℕ) : ℤ) := by push_cast; ring
    have hneg : (-1:ℂ) ^ (-((n:ℤ)+1)) = -((-1:ℂ)^n) := by
      rw [zpow_neg]
      have hsq : ((-1:ℂ) ^ ((n:ℤ)+1)) * ((-1:ℂ) ^ ((n:ℤ)+1)) = 1 := by
        rw [neg_one_zpow_eq_ite]
        split_ifs <;> norm_num
      rw [inv_eq_of_mul_eq_one_right hsq]
      rw [show ((n:ℤ)+1) = ((n+1:ℕ):ℤ) by push_cast; ring, zpow_natCast, pow_succ]
      ring
    rw [hneg, hcast, zpow_natCast]
    ring
  have hf_norm_nat : ∀ n : ℕ, ‖f (n:ℤ)‖ = ‖q‖^(3*n*n+2*n) := by
    intro n
    rw [hf_nat n, norm_mul]
    simp [norm_pow]
  have hf_norm_neg : ∀ n : ℕ, ‖f (-((n:ℤ)+1))‖ = ‖q‖^(3*n*n+4*n+1) := by
    intro n
    rw [hf_neg n, norm_neg, norm_mul]
    simp [norm_pow]
  have hp : Summable (fun n : ℕ => f (n+1)) := by
    apply Summable.of_norm
    have h := summable_exp_gauss ‖q‖ 1 (norm_nonneg q) hq1 (by norm_num) 3 8 (by norm_num)
    simp only [one_pow, one_mul] at h
    have h' : Summable (fun n : ℕ => ‖q‖^(3*n*n+8*n+5)) :=
      (h.mul_left (‖q‖^5)).congr (fun n => by rw [← pow_add]; congr 1; ring)
    refine h'.congr (fun n => ?_)
    rw [show ‖f (n+1)‖ = ‖q‖^(3*(n+1)*(n+1)+2*(n+1)) by
      have := hf_norm_nat (n+1)
      simpa using this]
    congr 1
    ring
  have hn : Summable (fun n : ℕ => f (-(n+1))) := by
    apply Summable.of_norm
    have h := summable_exp_gauss ‖q‖ 1 (norm_nonneg q) hq1 (by norm_num) 3 4 (by norm_num)
    simp only [one_pow, one_mul] at h
    have h' : Summable (fun n : ℕ => ‖q‖^(3*n*n+4*n+1)) :=
      (h.mul_left ‖q‖).congr (fun n => by rw [← pow_succ'])
    refine h'.congr (fun n => ?_)
    have := hf_norm_neg n
    simpa using this.symm
  have hterm : ∀ n : ℕ, f (n:ℤ) * q^(2*n+1) = - f (-(n+1)) := by
    intro n
    rw [hf_nat, hf_neg]
    rw [mul_assoc, ← pow_add]
    ring
  have hsum_nat : Summable (fun n : ℕ => f (n:ℤ)) := by
    have h := summable_exp_gauss ‖q‖ 1 (norm_nonneg q) hq1 (by norm_num) 3 2 (by norm_num)
    simp only [one_pow, one_mul] at h
    exact Summable.of_norm (h.congr (fun n => by rw [hf_norm_nat]))
  have hsum_mul : Summable (fun n : ℕ => f (n:ℤ) * q^(2*n+1)) := by
    have h := summable_exp_gauss ‖q‖ 1 (norm_nonneg q) hq1 (by norm_num) 3 4 (by norm_num)
    simp only [one_pow, one_mul] at h
    have h' : Summable (fun n : ℕ => ‖q‖^(3*n*n+4*n+1)) :=
      (h.mul_left ‖q‖).congr (fun n => by rw [← pow_succ'])
    apply Summable.of_norm
    refine h'.congr (fun n => ?_)
    rw [norm_mul, hf_norm_nat, norm_pow]
    rw [← pow_add]
    congr 1
    ring
  have hsplit : (∑' n : ℤ, f n) = (∑' n : ℕ, f (n+1)) + f 0 + ∑' n : ℕ, f (-(n+1)) :=
    tsum_of_add_one_of_neg_add_one hp hn
  rw [hsplit]
  have hzero : f 0 = 1 := by simp [f]
  have h1 : (∑' n : ℕ, f (n:ℤ) * (1 - q^(2*n+1))) =
      (∑' n : ℕ, f (n:ℤ)) - (∑' n : ℕ, f (n:ℤ) * q^(2*n+1)) := by
    rw [← Summable.tsum_sub hsum_nat hsum_mul]
    refine tsum_congr (fun n => ?_)
    ring
  have h2 : (∑' n : ℕ, f (n:ℤ)) = f 0 + ∑' n : ℕ, f (n+1) :=
    hsum_nat.tsum_eq_zero_add
  have h3 : (∑' n : ℕ, f (n:ℤ) * q^(2*n+1)) = - ∑' n : ℕ, f (-(n+1)) := by
    rw [← tsum_neg]
    exact tsum_congr hterm
  have hLHS : (∑' n : ℕ, (-1:ℂ)^n * q^(3*n*n+2*n) * (1 - q^(2*n+1))) =
      ∑' n : ℕ, f (n:ℤ) * (1 - q^(2*n+1)) := by
    refine tsum_congr (fun n => ?_)
    rw [hf_nat]
  rw [hLHS, h1, h2, h3]
  rw [hzero]
  ring

end
end RamanujanLostNotebook.PartI


