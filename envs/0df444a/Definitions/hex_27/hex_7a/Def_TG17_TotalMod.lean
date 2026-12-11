-- Prove2me | Definitions.hex_27.hex_7a.Def_TG17_TotalMod
-- name    : TG17_TotalMod
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T07:12:33.848506+00:00
-- url     : https://prove2.me/theorems/277a6d81-b19b-5ea3-9d7c-cfb9e1feed2a
-- title:
--   Type I port chunk TG17_TotalMod
-- statement:
--   Ported chunk of the calr3/ternary-goldbach type I formalization.
-- source:
--   https://github.com/calr3/ternary-goldbach

import Definitions.hex_34.hex_d8.Def_TG16_SecondNumerics
import Mathlib
open MeasureTheory
open scoped BigOperators Classical

-- ==== TypeITotalMod.lean ====
open Real Finset
open ArithmeticFunction (moebius)
open scoped ArithmeticFunction.Moebius

namespace TernaryGoldbach.MinorArcs

open TernaryGoldbach.Helfgott (eta2)

/-- Bound on `|∑_{m ≤ U/q, (m,2q)=1} μ(m)/m|`; we only need the trivial bound `1`. -/
noncomputable def muBound (U : ℝ) (q : ℕ) : ℝ := 1

/-- The bound on `|(log·η₂)^(-δ/2)|` from (B.17), (B.18): `min(2 - log 4, 96 log 2/(πδ)²)`. -/
noncomputable def logFourierBound (δ : ℝ) : ℝ :=
  if δ = 0 then 2 - Real.log 4 else min (2 - Real.log 4) (96 * Real.log 2 / (π * δ) ^ 2)

theorem abs_muSum_one_le {U : ℝ} {q : ℕ} (hq : 1 ≤ q) (hU : 0 < U) :
    |muSum U q (2 * q) fun _ => 1| ≤ muBound U q := by
  have h2q : 1 ≤ 2 * q := by omega
  have h1 : |muSum U q (2 * q) fun _ => 1| ≤ 1 := by
    have := Prelim.abs_sum_moebius_div_coprime_le_one (U / q) h2q
    simpa [muSum] using this
  simpa [muBound] using h1

theorem abs_muSum_log_le {x U : ℝ} {q : ℕ} (hq : 1 ≤ q) (hU : 0 < U) (hUx : U ≤ x) :
    |muSum U q (2 * q) fun m => Real.log (x / (m * q))| ≤
      (2 * q / Nat.totient (2 * q) + 2.67) + Real.log (x / U) * muBound U q := by
  have h2q : 1 ≤ 2 * q := by omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hsplit : (muSum U q (2 * q) fun m => Real.log (x / (m * q))) =
      (∑ n ∈ Icc 1 ⌊U / q⌋₊, if Nat.Coprime n (2 * q) then (μ n : ℝ) / n * Real.log (U / q / n)
        else 0) + Real.log (x / U) * muSum U q (2 * q) (fun _ => 1) := by
    unfold muSum
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun m hm => ?_
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (mem_Icc.1 hm).1
    split_ifs
    · dsimp only
      have hx0 : 0 < x := lt_of_lt_of_le hU hUx
      rw [show x / (m * q) = (U / q / m) * (x / U) by field_simp,
        Real.log_mul (by positivity) (by positivity)]
      ring
    · ring
  rw [hsplit]
  have h1 := Prelim.abs_sum_moebius_div_log_coprime_le (x := U / q) (by positivity) h2q
  have h2 := abs_muSum_one_le hq hU
  have hl : 0 ≤ Real.log (x / U) := Real.log_nonneg (by rw [le_div_iff₀ hU]; linarith)
  push_cast at h1
  refine (abs_add_le _ _).trans (add_le_add h1 ?_)
  rw [abs_mul, abs_of_nonneg hl]
  exact mul_le_mul_of_nonneg_left h2 hl

theorem norm_fourier_logeta2_half_le (δ : ℝ) :
    ‖fourier (fun t => Real.log t * eta2 t) (-(δ / 2))‖ ≤ logFourierBound δ := by
  unfold logFourierBound
  split_ifs with h
  · exact norm_fourier_logeta2_le _
  · refine le_min (norm_fourier_logeta2_le _) ?_
    have hd := norm_fourier_logeta2_le_decay (-(δ / 2))
    have hp : 0 < (π * δ) ^ 2 := by have := Real.pi_pos; positivity
    rw [le_div_iff₀ hp]
    calc ‖fourier (fun t => Real.log t * eta2 t) (-(δ / 2))‖ * (π * δ) ^ 2
        = (2 * π * -(δ / 2)) ^ 2 * ‖fourier (fun t => Real.log t * eta2 t) (-(δ / 2))‖ := by ring
      _ ≤ _ := hd

theorem typeI1_le {α x δ Q₀ U : ℝ} {a : ℤ} {q : ℕ} (h : Approx2 α x δ a q Q₀)
    (hU : √3 ≤ U) (hUx : U ≤ min (x / 4) (x / rexp 1)) (hUQ : U ≤ Q₀ / 2) :
    ‖typeILog α x U‖ ≤
      x / (2 * q) * minInv c₀ (π * δ) *
          ((2 * q / Nat.totient (2 * q) + 2.67) + Real.log (x / U) * muBound U q) +
        x / (2 * q) * logFourierBound δ * muBound U q +
        c₀ * (1 / 2 - 2 / π ^ 2) * (U ^ 2 / (4 * q * x) * Real.log (rexp (1 / 2) * x / U) +
          1 / rexp 1) +
        bound_4_41 x q U := by
  have hle := lemma_4_2_3 h hU hUx (Or.inr hUQ)
  obtain ⟨hq, -, -, hδQ₀, hqQ₀⟩ := h
  have hU0 : 0 < U := lt_of_lt_of_le (Real.sqrt_pos.2 (by norm_num)) hU
  have hx : 0 < x := by have := hUx.trans (min_le_left _ _); linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hM : Mof x δ q U = U := by
    unfold Mof
    split_ifs with hδ
    · rfl
    · refine min_eq_right ?_
      have hδp : 0 < |δ| := abs_pos.2 hδ
      have hQ0 : 0 < Q₀ := lt_of_lt_of_le hq0 hqQ₀
      have hQ₀ : Q₀ ≤ x / (|δ| * q) := by
        rw [abs_div, abs_of_pos hx, div_le_div_iff₀ hx (by positivity)] at hδQ₀
        rw [le_div_iff₀ (by positivity)]; nlinarith
      linarith
  refine hle.trans ?_
  unfold bound_4_40
  rw [hM]
  have hUx' : U ≤ x := by have := hUx.trans (min_le_left _ _); linarith
  have hmi : 0 ≤ minInv c₀ (π * δ) := by
    unfold minInv; split_ifs
    · norm_num
    · exact le_min zero_le_one (div_nonneg (by norm_num [c₀]) (sq_nonneg _))
  have hA := abs_muSum_log_le (x := x) hq hU0 hUx'
  have hB := abs_muSum_one_le hq hU0
  have hF := norm_fourier_logeta2_half_le δ
  have hc : 0 ≤ x / (2 * q) := by positivity
  have hmb : 0 ≤ muBound U q := by unfold muBound; norm_num
  have h1 : x / (2 * q) * minInv c₀ (π * δ) *
      |muSum U q (2 * q) fun m => Real.log (x / (m * q))| ≤ x / (2 * q) * minInv c₀ (π * δ) *
        ((2 * q / Nat.totient (2 * q) + 2.67) + Real.log (x / U) * muBound U q) :=
    mul_le_mul_of_nonneg_left hA (mul_nonneg hc hmi)
  have h2 : x / (2 * q) * ‖fourier (fun t => Real.log t * eta2 t) (-(δ / 2))‖ *
      |muSum U q (2 * q) fun _ => 1| ≤ x / (2 * q) * logFourierBound δ * muBound U q :=
    mul_le_mul (mul_le_mul_of_nonneg_left hF hc) hB (abs_nonneg _)
      (mul_nonneg hc ((norm_nonneg _).trans hF))
  linarith

end TernaryGoldbach.MinorArcs
-- ==== Aux.lean ====
open Real

namespace TernaryGoldbach.MinorArcs

/-- `δ₀ = max(2, |δ|/4)`. -/
noncomputable def delta0 (δ : ℝ) : ℝ := max 2 (|δ| / 4)

theorem delta0_ge (δ : ℝ) : 2 ≤ delta0 δ := le_max_left _ _

theorem sqrt_ge_2449 {T : ℝ} (hT : 6e6 ≤ T) : 2449 ≤ √T := by
  rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith

theorem sqrt_c₀_bounds : 5.6568 ≤ √c₀ ∧ √c₀ ≤ 5.6569 := by
  unfold c₀
  constructor
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  · rw [Real.sqrt_le_left (by norm_num)]; norm_num

theorem c₂_bounds : 0.6664 ≤ c₂ ∧ c₂ ≤ 0.6665 := by
  obtain ⟨h1, h2⟩ := sqrt_c₀_bounds
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  unfold c₂
  constructor
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [div_le_iff₀ (by positivity)]; nlinarith

theorem eta2'L1_le : eta2'L1 ≤ 5.5452 := by
  unfold eta2'L1; have := Real.log_two_lt_d9; linarith

theorem pi_two_div_sq_le : 2 / π ^ 2 ≤ 0.2026425 := by
  have := Real.pi_gt_d6
  rw [div_le_iff₀ (by positivity)]; nlinarith

/-- `min(1, c₀/(πδ)²) ≤ 2/δ₀`. -/
theorem minInv_le_delta0 (δ : ℝ) : minInv c₀ (π * δ) ≤ 2 / delta0 δ := by
  have hpi := Real.pi_gt_d4
  have h1 : minInv c₀ (π * δ) ≤ 1 := by
    unfold minInv; split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  unfold delta0
  rcases le_total 2 (|δ| / 4) with h | h
  · rw [max_eq_right h]
    have hδ0 : δ ≠ 0 := by intro h0; rw [h0] at h; norm_num at h
    unfold minInv
    rw [if_neg (mul_ne_zero Real.pi_pos.ne' hδ0)]
    refine (min_le_right _ _).trans ?_
    have hδ2 : |δ| ^ 2 = δ ^ 2 := sq_abs δ
    rw [div_le_div_iff₀ (by positivity) (by positivity), mul_pow, ← hδ2]
    have hc : c₀ = 32 := rfl
    rw [hc]
    have h8 : 8 * |δ| ≤ |δ| ^ 2 := by nlinarith
    have hp2 : 9.8 ≤ π ^ 2 := by nlinarith
    nlinarith
  · rw [max_eq_left h]; linarith

/-- `|(log·η₂)^(-δ/2)|`-bound `≤ 0.6138 · 2/δ₀`. -/
theorem logFB_le_delta0 (δ : ℝ) : logFourierBound δ ≤ 0.6138 * (2 / delta0 δ) := by
  have hpi := Real.pi_gt_d4
  have hl4 : 2 - Real.log 4 ≤ 0.6138 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_gt_d9; push_cast; linarith
  have h1 : logFourierBound δ ≤ 2 - Real.log 4 := by
    unfold logFourierBound; split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  unfold delta0
  rcases le_total 2 (|δ| / 4) with h | h
  · rw [max_eq_right h]
    have hδ0 : δ ≠ 0 := by intro h0; rw [h0] at h; norm_num at h
    unfold logFourierBound
    rw [if_neg hδ0]
    refine (min_le_right _ _).trans ?_
    have hδ2 : |δ| ^ 2 = δ ^ 2 := sq_abs δ
    rw [div_le_iff₀ (by positivity), mul_pow, ← hδ2]
    have := Real.log_two_lt_d9
    have : 0.6138 * (2 / (|δ| / 4)) * (π ^ 2 * |δ| ^ 2) = 4.9104 * π ^ 2 * |δ| := by
      field_simp; norm_num
    rw [this]
    nlinarith
  · rw [max_eq_left h, show (2 : ℝ) / 2 = 1 by norm_num]; linarith

theorem muBound_le_one (U : ℝ) (q : ℕ) : muBound U q ≤ 1 := by unfold muBound; norm_num

theorem muBound_nonneg (U : ℝ) (q : ℕ) (_hq : 1 ≤ q) : 0 ≤ muBound U q := by
  unfold muBound; norm_num

theorem totient_le_totient_two_mul (q : ℕ) : Nat.totient q ≤ Nat.totient (2 * q) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  exact Nat.le_of_dvd (Nat.totient_pos.2 (by omega)) (Nat.totient_dvd_of_dvd (dvd_mul_left q 2))

theorem log_1e6_ge : (13.81 : ℝ) ≤ Real.log 1e6 := by
  have := le_log_num (z := 1e6) 13 0.81 (by norm_num) (by norm_num) (by norm_num [taylor6])
  norm_num at this ⊢; linarith

theorem log_1381_ge : (2.625 : ℝ) ≤ Real.log 13.81 := by
  have := le_log_num (z := 13.81) 2 0.625 (by norm_num) (by norm_num) (by norm_num [taylor6])
  norm_num at this ⊢; linarith

end TernaryGoldbach.MinorArcs


