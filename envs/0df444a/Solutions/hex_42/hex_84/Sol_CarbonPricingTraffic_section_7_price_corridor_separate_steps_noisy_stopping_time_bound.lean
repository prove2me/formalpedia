-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_separate_steps_noisy_stopping_time_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:20:46.208642+00:00
-- url     : https://prove2.me/submissions/8d29aa24-1d20-4e36-9bba-c1f37fd7755f

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_87.hex_99.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_separate_steps_linear_rate
import Theorems.hex_38.hex_56.Thm_CarbonPricingTraffic_section_7_price_corridor_separate_steps_noisy_stopping_rule

namespace MNoisy

theorem sqrt_sum_add_le {J : Type} [Fintype J] (f h : J → ℝ) :
    Real.sqrt (∑ j, (f j + h j) ^ 2) ≤ Real.sqrt (∑ j, f j ^ 2) + Real.sqrt (∑ j, h j ^ 2) := by
  have hF : 0 ≤ ∑ j, f j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hH : 0 ≤ ∑ j, h j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs : (∑ j, f j * h j) ^ 2 ≤ (∑ j, f j ^ 2) * (∑ j, h j ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hfh : ∑ j, f j * h j ≤ Real.sqrt (∑ j, f j ^ 2) * Real.sqrt (∑ j, h j ^ 2) := by
    rw [← Real.sqrt_mul hF]
    exact Real.le_sqrt_of_sq_le hcs
  have hexp : ∑ j, (f j + h j) ^ 2 = ∑ j, f j ^ 2 + 2 * ∑ j, f j * h j + ∑ j, h j ^ 2 := by
    simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Real.sqrt_le_left (by positivity)]
  rw [hexp]
  have h1 := Real.sq_sqrt hF
  have h2 := Real.sq_sqrt hH
  nlinarith

end MNoisy

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2 / w j))
    (α : ℝ) (hα : 0 < α) (hκ0 : 0 < κ) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + α * w j * (obs k j - B j))))
    (V : ℝ) (hV : ∀ k,
      Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ V) :
    ∀ θ > 2 * α * V / (1 - Real.sqrt (1 - α * κ)), ∀ n : ℕ,
      Real.log (4 * (∑ j, (lam 0 j - ls j) ^ 2 / w j) /
          (θ - 2 * α * V / (1 - Real.sqrt (1 - α * κ))) ^ 2) ≤ α * κ * n →
        Real.sqrt (∑ j, (lam n j - lam (n + 1) j) ^ 2 / w j) ≤ θ ∧
        (1 - Real.sqrt (1 - α * κ)) * Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) ≤ θ + α * V := by
  intro θ hθ n hlog
  set q := Real.sqrt (1 - α * κ) with hq
  set D0 := ∑ j, (lam 0 j - ls j) ^ 2 / w j with hD0
  have hακ0 : 0 < α * κ := mul_pos hα hκ0
  have hc : 0 ≤ 1 - α * κ := by linarith
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq1 : q < 1 := by
    rw [hq, Real.sqrt_lt' one_pos]
    linarith
  have h1q : 0 < 1 - q := by linarith
  have hD0n : 0 ≤ D0 := Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hw j).le
  have hV0 : 0 ≤ V := (Real.sqrt_nonneg _).trans (hV 0)
  set R := θ - 2 * α * V / (1 - q) with hR
  have hRpos : 0 < R := by rw [hR]; linarith
  -- (1 - ακ)^n ≤ exp(-ακ n)
  have hpow : (1 - α * κ) ^ n ≤ Real.exp (-(α * κ * n)) := by
    have h1 : 1 - α * κ ≤ Real.exp (-(α * κ)) := by
      have := Real.add_one_le_exp (-(α * κ))
      linarith
    calc (1 - α * κ) ^ n ≤ Real.exp (-(α * κ)) ^ n := pow_le_pow_left₀ hc h1 n
      _ = Real.exp (-(α * κ * n)) := by
          rw [← Real.exp_nat_mul]
          ring_nf
  -- 4 exp(-ακ n) D0 ≤ R²
  have hkey : 4 * (Real.exp (-(α * κ * n)) * D0) ≤ R ^ 2 := by
    rcases hD0n.eq_or_lt with h | h
    · rw [← h, mul_zero, mul_zero]
      exact sq_nonneg _
    · have hR2 : 0 < R ^ 2 := pow_pos hRpos 2
      have hpos : 0 < 4 * D0 / R ^ 2 := div_pos (by linarith) hR2
      have hx : 4 * D0 / R ^ 2 ≤ Real.exp (α * κ * n) :=
        calc 4 * D0 / R ^ 2 = Real.exp (Real.log (4 * D0 / R ^ 2)) := (Real.exp_log hpos).symm
          _ ≤ Real.exp (α * κ * n) := Real.exp_le_exp.mpr hlog
      have hx2 : 4 * D0 ≤ Real.exp (α * κ * n) * R ^ 2 := (div_le_iff₀ hR2).mp hx
      have he : Real.exp (-(α * κ * n)) * Real.exp (α * κ * n) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hepos : 0 < Real.exp (-(α * κ * n)) := Real.exp_pos _
      calc 4 * (Real.exp (-(α * κ * n)) * D0) = Real.exp (-(α * κ * n)) * (4 * D0) := by ring
        _ ≤ Real.exp (-(α * κ * n)) * (Real.exp (α * κ * n) * R ^ 2) :=
            mul_le_mul_of_nonneg_left hx2 hepos.le
        _ = R ^ 2 := by rw [← mul_assoc, he, one_mul]
  have hsq : (2 * (q ^ n * Real.sqrt D0)) ^ 2 ≤ R ^ 2 := by
    have e1 : (q ^ n) ^ 2 = (1 - α * κ) ^ n := by
      rw [← pow_mul, mul_comm n 2, pow_mul, hq, Real.sq_sqrt hc]
    have e2 : Real.sqrt D0 ^ 2 = D0 := Real.sq_sqrt hD0n
    have : (2 * (q ^ n * Real.sqrt D0)) ^ 2 = 4 * ((1 - α * κ) ^ n * D0) := by
      rw [mul_pow, mul_pow, e1, e2]; ring
    rw [this]
    have := mul_le_mul_of_nonneg_right hpow hD0n
    linarith
  have hle2 : 2 * (q ^ n * Real.sqrt D0) ≤ R := by
    have hnn : 0 ≤ 2 * (q ^ n * Real.sqrt D0) :=
      mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hq0 n) (Real.sqrt_nonneg _))
    nlinarith
  -- distance bound from the noisy linear rate
  have hrate := section_7_price_corridor_noisy_separate_steps_linear_rate N τ μ hμ hsm g B w hw xs
    hxs ls xstar hxstar lo hi hlo hlsb hup hdown κ hκ α hα hακ hαC lam h0 obs hstep V hV
  have hgeom : ∀ m, ∑ i ∈ Finset.range m, q ^ i ≤ 1 / (1 - q) := by
    intro m
    rw [geom_sum_eq hq1.ne m]
    have e : (q ^ m - 1) / (q - 1) = (1 - q ^ m) / (1 - q) := by
      rw [← neg_div_neg_eq]; ring_nf
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 m]) h1q.le
  have hsn : ∀ m, Real.sqrt (∑ j, (lam m j - ls j) ^ 2 / w j) ≤
      q ^ m * Real.sqrt D0 + α * V / (1 - q) := by
    intro m
    have h1 := hrate m
    have h2 : α * V * ∑ i ∈ Finset.range m, q ^ i ≤ α * V * (1 / (1 - q)) :=
      mul_le_mul_of_nonneg_left (hgeom m) (mul_nonneg hα.le hV0)
    have e : α * V * (1 / (1 - q)) = α * V / (1 - q) := by ring
    linarith
  have hws : ∀ j (a : ℝ), a ^ 2 / w j = (a / Real.sqrt (w j)) ^ 2 := fun j a => by
    rw [div_pow, Real.sq_sqrt (hw j).le]
  have htri := MNoisy.sqrt_sum_add_le (fun j => (lam n j - ls j) / Real.sqrt (w j))
    (fun j => (ls j - lam (n + 1) j) / Real.sqrt (w j))
  have hsplit : ∑ j, (lam n j - lam (n + 1) j) ^ 2 / w j =
      ∑ j, ((lam n j - ls j) / Real.sqrt (w j) + (ls j - lam (n + 1) j) / Real.sqrt (w j)) ^ 2 :=
    Finset.sum_congr rfl fun j _ => by rw [hws j, ← add_div]; ring_nf
  have e1 : ∑ j, ((lam n j - ls j) / Real.sqrt (w j)) ^ 2 = ∑ j, (lam n j - ls j) ^ 2 / w j :=
    Finset.sum_congr rfl fun j _ => (hws j _).symm
  have e2 : ∑ j, ((ls j - lam (n + 1) j) / Real.sqrt (w j)) ^ 2 =
      ∑ j, (lam (n + 1) j - ls j) ^ 2 / w j :=
    Finset.sum_congr rfl fun j _ => by rw [← hws j]; ring
  rw [← hsplit, e1, e2] at htri
  have h1 := hsn n
  have h2 := hsn (n + 1)
  have hqn : q ^ (n + 1) * Real.sqrt D0 ≤ q ^ n * Real.sqrt D0 := by
    have := mul_nonneg (pow_nonneg hq0 n) (Real.sqrt_nonneg D0)
    rw [pow_succ]
    nlinarith
  have e3 : 2 * α * V / (1 - q) = α * V / (1 - q) + α * V / (1 - q) := by ring
  have hfire : Real.sqrt (∑ j, (lam n j - lam (n + 1) j) ^ 2 / w j) ≤ θ := by linarith
  have hstop := section_7_price_corridor_separate_steps_noisy_stopping_rule N τ μ hμ hsm g B w hw xs
    hxs ls xstar hxstar lo hi hlo hlsb hup hdown κ hκ α hα hκ0 hακ hαC lam h0 obs hstep V hV θ hθ
  exact ⟨hfire, hstop.1 n hfire⟩
