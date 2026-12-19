-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_separate_steps_noisy_stopping_rule
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:39:34.99269+00:00
-- url     : https://prove2.me/submissions/241bbb5c-7f9d-4f0e-960d-a42cf1bd4d32

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_18.hex_7c.Thm_CarbonPricingTraffic_section_7_price_corridor_separate_steps_noisy_residual_error_bound
import Theorems.hex_87.hex_99.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_separate_steps_linear_rate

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
    ∀ θ > 2 * α * V / (1 - Real.sqrt (1 - α * κ)),
      (∀ n, Real.sqrt (∑ j, (lam n j - lam (n + 1) j) ^ 2 / w j) ≤ θ →
        (1 - Real.sqrt (1 - α * κ)) * Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) ≤ θ + α * V) ∧
      (∃ n, Real.sqrt (∑ j, (lam n j - lam (n + 1) j) ^ 2 / w j) ≤ θ) := by
  intro θ hθ
  have hlohi : ∀ j, lo j ≤ hi j := fun j => (hlsb j).1.trans (hlsb j).2
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k => rw [hstep k j]; exact (hlo j).trans (le_min (hlohi j) (le_max_left _ _))
  set q := Real.sqrt (1 - α * κ) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq1 : q < 1 := by
    rw [hq, Real.sqrt_lt' one_pos]
    have : 0 < α * κ := mul_pos hα hκ0
    linarith
  have h1q : 0 < 1 - q := by linarith
  have hV0 : 0 ≤ V := (Real.sqrt_nonneg _).trans (hV 0)
  refine ⟨fun n hn => ?_, ?_⟩
  · -- correctness from the weighted noisy residual certificate
    have hres := section_7_price_corridor_separate_steps_noisy_residual_error_bound N τ μ hμ hsm g B
      w hw xs hxs ls xstar hxstar lo hi hlo hlsb hup hdown κ hκ α hα hακ hαC (lam n) (hnn n) (obs n)
      V (hV n)
    have hP : ∀ j, min (hi j) (max (lo j) (lam n j + α * w j * (obs n j - B j))) = lam (n + 1) j :=
      fun j => (hstep n j).symm
    simp only [hP] at hres
    linarith
  · -- termination from the weighted noisy linear rate
    have hrate := section_7_price_corridor_noisy_separate_steps_linear_rate N τ μ hμ hsm g B w hw xs
      hxs ls xstar hxstar lo hi hlo hlsb hup hdown κ hκ α hα hακ hαC lam h0 obs hstep V hV
    have hgeom : ∀ n, ∑ i ∈ Finset.range n, q ^ i ≤ 1 / (1 - q) := by
      intro n
      rw [geom_sum_eq hq1.ne n]
      have e : (q ^ n - 1) / (q - 1) = (1 - q ^ n) / (1 - q) := by
        rw [← neg_div_neg_eq]; ring_nf
      rw [e]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 n]) h1q.le
    set s0 := Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) with hs0
    have hsn : ∀ n, Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) ≤ q ^ n * s0 + α * V / (1 - q) := by
      intro n
      have h1 := hrate n
      have h2 : α * V * ∑ i ∈ Finset.range n, q ^ i ≤ α * V * (1 / (1 - q)) :=
        mul_le_mul_of_nonneg_left (hgeom n) (mul_nonneg hα.le hV0)
      have e : α * V * (1 / (1 - q)) = α * V / (1 - q) := by ring
      linarith
    have ht : Filter.Tendsto (fun n : ℕ => (1 + q) * q ^ n * s0) Filter.atTop (nhds 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (1 + q)).mul_const s0
      simpa using this
    have hgap : 0 < θ - 2 * α * V / (1 - q) := by linarith
    obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp ht) _ hgap
    refine ⟨N0, ?_⟩
    have hsmall : (1 + q) * q ^ N0 * s0 < θ - 2 * α * V / (1 - q) := by
      have h := hN0 N0 le_rfl
      rw [Real.dist_eq, sub_zero] at h
      exact lt_of_abs_lt h
    have hws : ∀ j (a : ℝ), a ^ 2 / w j = (a / Real.sqrt (w j)) ^ 2 := fun j a => by
      rw [div_pow, Real.sq_sqrt (hw j).le]
    have htri := MNoisy.sqrt_sum_add_le (fun j => (lam N0 j - ls j) / Real.sqrt (w j))
      (fun j => (ls j - lam (N0 + 1) j) / Real.sqrt (w j))
    have hsplit : ∑ j, (lam N0 j - lam (N0 + 1) j) ^ 2 / w j =
        ∑ j, ((lam N0 j - ls j) / Real.sqrt (w j) + (ls j - lam (N0 + 1) j) / Real.sqrt (w j)) ^ 2 :=
      Finset.sum_congr rfl fun j _ => by rw [hws j, ← add_div]; ring_nf
    have e1 : ∑ j, ((lam N0 j - ls j) / Real.sqrt (w j)) ^ 2 = ∑ j, (lam N0 j - ls j) ^ 2 / w j :=
      Finset.sum_congr rfl fun j _ => (hws j _).symm
    have e2 : ∑ j, ((ls j - lam (N0 + 1) j) / Real.sqrt (w j)) ^ 2 =
        ∑ j, (lam (N0 + 1) j - ls j) ^ 2 / w j :=
      Finset.sum_congr rfl fun j _ => by rw [← hws j]; ring
    rw [← hsplit, e1, e2] at htri
    have h1 := hsn N0
    have h2 := hsn (N0 + 1)
    have e3 : 2 * α * V / (1 - q) = α * V / (1 - q) + α * V / (1 - q) := by ring
    have e4 : (1 + q) * q ^ N0 * s0 = q ^ N0 * s0 + q ^ (N0 + 1) * s0 := by ring
    linarith
