-- Prove2me | solution 1 for OfflineStochMatch.Attenuation.rest_survival_envelope
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T18:53:33.916497+00:00
-- url     : https://prove2.me/submissions/5129647b-0965-4456-abcf-cf94f1e0470d

import Mathlib

namespace OfflineStochMatch.Attenuation.EnvProof

lemma one_sub_le_exp_quad (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    1 - x ≤ Real.exp (-(x + x ^ 2 / 2)) := by
  have hb := Real.exp_bound (x := x) (by rw [abs_le]; constructor <;> linarith) (n := 3) (by norm_num)
  have hx : |x| = x := abs_of_nonneg h0
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hx] at hb
  norm_num [Nat.factorial] at hb
  have hu : Real.exp x ≤ 1 + x + x ^ 2 / 2 + 2 / 9 * x ^ 3 := by
    have := (abs_le.1 hb).2; nlinarith
  have hkey : Real.exp x * (1 - x) ≤ 1 - x ^ 2 / 2 := by
    have := mul_le_mul_of_nonneg_right hu (by linarith : (0:ℝ) ≤ 1 - x)
    nlinarith [pow_nonneg h0 3, pow_nonneg h0 4]
  have hq : 1 - x ^ 2 / 2 ≤ Real.exp (-(x ^ 2 / 2)) := by
    have := Real.add_one_le_exp (-(x ^ 2 / 2)); linarith
  have hsplit : Real.exp (-(x + x ^ 2 / 2)) = Real.exp (-x) * Real.exp (-(x ^ 2 / 2)) := by
    rw [← Real.exp_add]; ring_nf
  have hex : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos (-x)
  rw [hsplit]
  calc 1 - x = Real.exp (-x) * (Real.exp x * (1 - x)) := by rw [← mul_assoc, hex, one_mul]
    _ ≤ Real.exp (-x) * (1 - x ^ 2 / 2) := mul_le_mul_of_nonneg_left hkey hpos.le
    _ ≤ Real.exp (-x) * Real.exp (-(x ^ 2 / 2)) := mul_le_mul_of_nonneg_left hq hpos.le

/-- Per-edge lower envelope (log-concavity). -/
lemma edge_lo (x p ab v : ℝ) (hx0 : 0 ≤ x) (hxa : x ≤ ab) (hab0 : 0 < ab) (hab1 : ab < 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (v + Real.log (1 - v * ab) / ab) * (x / (1 - p * x / 2))
      ≤ v * (x / (1 - p * x / 2)) + Real.log (1 - v * x) := by
  have hq : 0 < 1 - p * x / 2 := by nlinarith
  set κ := x / (1 - p * x / 2) with hκ
  have hκq : κ * (1 - p * x / 2) = x := div_mul_cancel₀ _ hq.ne'
  have hxκ : x ≤ κ := by
    have h0 : 0 ≤ κ := div_nonneg hx0 hq.le
    have := mul_nonneg h0 (by positivity : 0 ≤ p * x / 2)
    linarith
  have hvab : v * ab ≤ ab := mul_le_of_le_one_left hab0.le hv1
  have hpos : 0 < 1 - v * ab := by linarith
  have hL : Real.log (1 - v * ab) ≤ 0 :=
    Real.log_nonpos hpos.le (by have := mul_nonneg hv0 hab0.le; linarith)
  set t := x / ab with ht
  have ht0 : 0 ≤ t := div_nonneg hx0 hab0.le
  have ht1 : t ≤ 1 := (div_le_one hab0).2 hxa
  have htab : t * ab = x := div_mul_cancel₀ _ hab0.ne'
  have hconc := (strictConcaveOn_log_Ioi.concaveOn).2 (Set.mem_Ioi.2 one_pos)
    (Set.mem_Ioi.2 hpos) (by linarith : (0 : ℝ) ≤ 1 - t) ht0 (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hconc
  have harg : (1 - t) * 1 + t * (1 - v * ab) = 1 - v * x := by
    rw [← htab]; ring
  rw [harg] at hconc
  -- t * log ≥ (κ/ab) * log
  have h2 : (κ / ab) * Real.log (1 - v * ab) ≤ t * Real.log (1 - v * ab) := by
    apply mul_le_mul_of_nonpos_right _ hL
    exact div_le_div_of_nonneg_right hxκ hab0.le
  have e1 : (v + Real.log (1 - v * ab) / ab) * κ = v * κ + (κ / ab) * Real.log (1 - v * ab) := by
    field_simp
  rw [e1]; linarith

/-- Per-edge upper envelope. -/
lemma edge_hi (x p ab v : ℝ) (hx0 : 0 ≤ x) (hxa : x ≤ ab) (hab1 : ab < 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    v * (x / (1 - p * x / 2)) + Real.log (1 - v * x)
      ≤ (v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4) * (x / (1 - p * x / 2)) := by
  have hab0 : 0 ≤ ab := le_trans hx0 hxa
  have hx1 : x < 1 := lt_of_le_of_lt hxa hab1
  have hq : 0 < 1 - p * x / 2 := by nlinarith
  set κ := x / (1 - p * x / 2) with hκ
  have hκq : κ * (1 - p * x / 2) = x := div_mul_cancel₀ _ hq.ne'
  have hκ0 : 0 ≤ κ := div_nonneg hx0 hq.le
  have hxκ : x ≤ κ := by
    have := mul_nonneg hκ0 (by positivity : 0 ≤ p * x / 2)
    linarith
  have hvx : v * x ≤ x := mul_le_of_le_one_left hx0 hv1
  have hvx0 : 0 ≤ v * x := mul_nonneg hv0 hx0
  have hpos : 0 < 1 - v * x := by linarith
  have hlog : Real.log (1 - v * x) ≤ -(v * x + (v * x) ^ 2 / 2) := by
    have h := one_sub_le_exp_quad (v * x) hvx0 (by linarith)
    have := Real.log_le_log hpos h
    rwa [Real.log_exp] at this
  -- algebra
  have hd : κ - x = p * κ * x / 2 := by linear_combination hκq
  have hx2 : κ * x - κ * x ^ 2 / 2 ≤ x ^ 2 := by
    have : x ^ 2 = κ * x - p * κ * x ^ 2 / 2 := by linear_combination (-x) * hκq
    have h3 : p * κ * x ^ 2 ≤ κ * x ^ 2 := by
      have := mul_le_mul_of_nonneg_right hp1 (mul_nonneg hκ0 (sq_nonneg x)); nlinarith
    linarith
  have hM : 0 ≤ κ * (ab - x) / 2 := by have := mul_nonneg hκ0 (sub_nonneg.2 hxa); linarith
  have hbr : κ * ab / 2 - κ * ab ^ 2 / 4 - x ^ 2 / 2 ≤ κ * (ab - x) / 2 := by
    have : x ^ 2 ≤ ab ^ 2 := pow_le_pow_left₀ hx0 hxa 2
    have h4 : κ * x ^ 2 ≤ κ * ab ^ 2 := mul_le_mul_of_nonneg_left this hκ0
    linarith
  have hv2 : v ^ 2 ≤ v := by nlinarith
  have s1 : v ^ 2 * (κ * ab / 2 - κ * ab ^ 2 / 4 - x ^ 2 / 2) ≤ v ^ 2 * (κ * (ab - x) / 2) :=
    mul_le_mul_of_nonneg_left hbr (sq_nonneg v)
  have s2 : v ^ 2 * (κ * (ab - x) / 2) ≤ v * (κ * (ab - x) / 2) :=
    mul_le_mul_of_nonneg_right hv2 hM
  have s3 : v * (p * κ * x / 2) ≤ v * (κ * x / 2) := by
    apply mul_le_mul_of_nonneg_left _ hv0
    have := mul_le_mul_of_nonneg_right hp1 (mul_nonneg hκ0 hx0); linarith
  have e : v * κ - v * x = v * (p * κ * x / 2) := by rw [← hd]; ring
  nlinarith [s1, s2, s3, e, hlog]

lemma prod_eq_exp {ι : Type} [DecidableEq ι] (E : Finset ι) (a : ι → ℝ) (v : ℝ)
    (h : ∀ g ∈ E, 0 < 1 - v * a g) :
    ∏ g ∈ E, (1 - v * a g) = Real.exp (∑ g ∈ E, Real.log (1 - v * a g)) := by
  rw [Real.exp_sum]
  exact Finset.prod_congr rfl (fun g hg => (Real.exp_log (h g hg)).symm)

theorem envelope {ι : Type} [DecidableEq ι] (E : Finset ι) (a p : ι → ℝ) (ab v Kc : ℝ)
    (hab0 : 0 < ab) (hab1 : ab < 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (h : ∀ g ∈ E, 0 ≤ a g ∧ a g ≤ ab ∧ 0 ≤ p g ∧ p g ≤ 1) :
    Real.exp (-(v * (∑ g ∈ E, a g / (1 - p g * a g / 2) + Kc))
        + (v + Real.log (1 - v * ab) / ab) * ∑ g ∈ E, a g / (1 - p g * a g / 2))
      ≤ Real.exp (-(v * Kc)) * ∏ g ∈ E, (1 - v * a g) ∧
    Real.exp (-(v * Kc)) * ∏ g ∈ E, (1 - v * a g)
      ≤ Real.exp (-(v * (∑ g ∈ E, a g / (1 - p g * a g / 2) + Kc))
        + (v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4) * ∑ g ∈ E, a g / (1 - p g * a g / 2)) := by
  have hpos : ∀ g ∈ E, 0 < 1 - v * a g := by
    intro g hg
    obtain ⟨h1, h2, -, -⟩ := h g hg
    have : v * a g ≤ a g := mul_le_of_le_one_left h1 hv1
    linarith
  rw [prod_eq_exp E a v hpos, ← Real.exp_add]
  have hsum : -(v * Kc) + ∑ g ∈ E, Real.log (1 - v * a g)
      = -(v * (∑ g ∈ E, a g / (1 - p g * a g / 2) + Kc))
        + ∑ g ∈ E, (v * (a g / (1 - p g * a g / 2)) + Real.log (1 - v * a g)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  rw [hsum]
  constructor
  · apply Real.exp_le_exp.2
    have : (v + Real.log (1 - v * ab) / ab) * ∑ g ∈ E, a g / (1 - p g * a g / 2)
        ≤ ∑ g ∈ E, (v * (a g / (1 - p g * a g / 2)) + Real.log (1 - v * a g)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro g hg
      obtain ⟨h1, h2, h3, h4⟩ := h g hg
      exact edge_lo (a g) (p g) ab v h1 h2 hab0 hab1 h3 h4 hv0 hv1
    linarith
  · apply Real.exp_le_exp.2
    have : ∑ g ∈ E, (v * (a g / (1 - p g * a g / 2)) + Real.log (1 - v * a g))
        ≤ (v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4) * ∑ g ∈ E, a g / (1 - p g * a g / 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro g hg
      obtain ⟨h1, h2, h3, h4⟩ := h g hg
      exact edge_hi (a g) (p g) ab v h1 h2 hab1 h3 h4 hv0 hv1
    linarith

end OfflineStochMatch.Attenuation.EnvProof


open OfflineStochMatch.Attenuation in
theorem solution {ι : Type} [DecidableEq ι] (E : Finset ι) (a p : ι → ℝ)
    (ab v Kc : ℝ) (hab0 : 0 < ab) (hab1 : ab < 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (h : ∀ g ∈ E, 0 ≤ a g ∧ a g ≤ ab ∧ 0 ≤ p g ∧ p g ≤ 1) :
    Real.exp (-(v * (∑ g ∈ E, a g / (1 - p g * a g / 2) + Kc))
        + (v + Real.log (1 - v * ab) / ab) * ∑ g ∈ E, a g / (1 - p g * a g / 2))
      ≤ Real.exp (-(v * Kc)) * ∏ g ∈ E, (1 - v * a g) ∧
    Real.exp (-(v * Kc)) * ∏ g ∈ E, (1 - v * a g)
      ≤ Real.exp (-(v * (∑ g ∈ E, a g / (1 - p g * a g / 2) + Kc))
        + (v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4) * ∑ g ∈ E, a g / (1 - p g * a g / 2)) :=
  EnvProof.envelope E a p ab v Kc hab0 hab1 hv0 hv1 h
