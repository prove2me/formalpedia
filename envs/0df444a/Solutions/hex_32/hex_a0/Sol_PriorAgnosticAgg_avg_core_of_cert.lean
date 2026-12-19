-- Prove2me | solution 1 for PriorAgnosticAgg.avg_core_of_cert
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:43:49.248599+00:00
-- url     : https://prove2.me/submissions/85c8400e-5312-470a-8e21-3d3f1eef4939

import Mathlib
import Definitions.hex_8f.hex_a4.Def_PriorAgnosticAgg_avgCert

namespace PriorAgnosticAgg

namespace AvgCore

/-! ### The concavity reduction -/

/-- `Gf l α γ U V` is `s (s + V) R − D²` written in `U = x + y`, `V = x y`. -/
noncomputable def Gf (l α γ U V : ℝ) : ℝ :=
  l*(1-l)*(l*(1-l)+V)*(1/16 + α*U + γ*V) - (U*(V-l*(1-l))/2 - (1-2*l)*V)^(2:ℕ)

lemma Gf_conc (l α γ U V u1 u2 : ℝ) (h1 : u1 ≤ U) (h2 : U ≤ u2)
    (g1 : 0 ≤ Gf l α γ u1 V) (g2 : 0 ≤ Gf l α γ u2 V) : 0 ≤ Gf l α γ U V := by
  have hid : (u2 - u1) * Gf l α γ U V = (u2 - U) * Gf l α γ u1 V + (U - u1) * Gf l α γ u2 V
      + (V - l*(1-l))^(2:ℕ)/4 * ((U - u1) * (u2 - U) * (u2 - u1)) := by simp only [Gf]; ring
  rcases eq_or_lt_of_le (le_trans h1 h2) with he | hlt
  · have : U = u1 := by linarith
    rw [this]; exact g1
  · have e1 : 0 ≤ u2 - U := by linarith
    have e2 : 0 ≤ U - u1 := by linarith
    have e3 : 0 ≤ u2 - u1 := by linarith
    have : 0 ≤ (u2 - u1) * Gf l α γ U V := by rw [hid]; positivity
    by_contra hneg; push Not at hneg
    have := mul_neg_of_pos_of_neg (sub_pos.2 hlt) hneg
    linarith

theorem core_gen (l α γ x y : ℝ) (hl0 : 0 < l) (hl1 : l ≤ 1/2)
    (hx0 : -l ≤ x) (hx1 : x ≤ 1 - l) (hy0 : -l ≤ y) (hy1 : y ≤ 1 - l)
    (hA : ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      r * (1 - r)^(2:ℕ) ≤ 4 * l * (1/16 + α * ((1 - l) + (r - l)) + γ * ((1 - l) * (r - l))))
    (hB : ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      r^(2:ℕ) * (1 - r) ≤ 4 * (1 - l) * (1/16 + α * (-l + (r - l)) + γ * (-l * (r - l))))
    (hC : ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
      ((l^(2:ℕ) + w*(1-2*l) + l*(1-l)) * (l^(2:ℕ) + w*(1-2*l) - l*(1-l)) - (1 - 2*l) * (l^(2:ℕ) + w*(1-2*l)))^(2:ℕ)
        ≤ l*(1-l) * (l*(1-l) + (l^(2:ℕ) + w*(1-2*l))) *
          (1/16 + α * (2 * ((l^(2:ℕ) + w*(1-2*l)) + l*(1-l))) + γ * (l^(2:ℕ) + w*(1-2*l)))) :
    ((x + y) * (x * y - l*(1-l)) / 2 - (1 - 2*l) * (x * y))^(2:ℕ)
      ≤ l*(1-l) * (l*(1-l) + x*y) * (1/16 + α * (x + y) + γ * (x * y)) := by
  suffices h : 0 ≤ Gf l α γ (x+y) (x*y) by simp only [Gf] at h; linarith
  have hl1' : 0 < 1 - l := by linarith
  have hxl : 0 ≤ x + l := by linarith
  have hyl : 0 ≤ y + l := by linarith
  have hxu : 0 ≤ 1 - l - x := by linarith
  have hyu : 0 ≤ 1 - l - y := by linarith
  have hsv : 0 ≤ l*(1-l) + x*y := by
    have := mul_nonneg hxl hyl; have := mul_nonneg hxu hyu
    nlinarith
  have hvle : x*y ≤ (1-l)^(2:ℕ) := by
    have := mul_nonneg hxu hyl; have := mul_nonneg hxl hyu
    nlinarith
  obtain ⟨rA, hrA'⟩ : ∃ rA : ℝ, (1-l)*rA = (1-l)*l + x*y :=
    ⟨l + x*y/(1-l), by rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hl1')]⟩
  have hvA : x*y = (1-l)*(rA - l) := by linarith
  have hrA0 : 0 ≤ rA := by nlinarith
  have hrA1 : rA ≤ 1 := by nlinarith
  have gA : 0 ≤ Gf l α γ (1 - 2*l + rA) (x*y) := by
    rw [hvA]
    have e : Gf l α γ (1 - 2*l + rA) ((1-l)*(rA-l)) = (1-l)^(2:ℕ)*rA*
        (4 * l * (1/16 + α * ((1 - l) + (rA - l)) + γ * ((1 - l) * (rA - l))) - rA*(1-rA)^(2:ℕ))/4 := by
      simp only [Gf]; ring
    rw [e]
    have := hA rA hrA0 hrA1
    have : 0 ≤ 4 * l * (1/16 + α * ((1 - l) + (rA - l)) + γ * ((1 - l) * (rA - l))) - rA*(1-rA)^(2:ℕ) := by
      linarith
    positivity
  have hu2 : x + y ≤ 1 - 2*l + rA := by
    have := mul_nonneg hxu hyu
    nlinarith
  rcases le_or_gt (x*y) (l^(2:ℕ)) with hv | hv
  · obtain ⟨rB, hrB'⟩ : ∃ rB : ℝ, l*rB = l*l - x*y :=
      ⟨l - x*y/l, by rw [mul_sub, mul_div_cancel₀ _ (ne_of_gt hl0)]⟩
    have hvB : x*y = -l*(rB - l) := by linarith
    have hrB0 : 0 ≤ rB := by nlinarith
    have hrB1 : rB ≤ 1 := by nlinarith
    have gB : 0 ≤ Gf l α γ (rB - 2*l) (x*y) := by
      rw [hvB]
      have e : Gf l α γ (rB - 2*l) (-l*(rB-l)) = l^(2:ℕ)*(1-rB)*
          (4 * (1 - l) * (1/16 + α * (-l + (rB - l)) + γ * (-l * (rB - l))) - rB^(2:ℕ)*(1-rB))/4 := by
        simp only [Gf]; ring
      rw [e]
      have := hB rB hrB0 hrB1
      have : 0 ≤ 4 * (1 - l) * (1/16 + α * (-l + (rB - l)) + γ * (-l * (rB - l))) - rB^(2:ℕ)*(1-rB) := by
        linarith
      have : 0 ≤ 1 - rB := by linarith
      positivity
    have hu1 : rB - 2*l ≤ x + y := by
      have := mul_nonneg hxl hyl
      nlinarith
    exact Gf_conc _ _ _ _ _ _ _ hu1 hu2 gB gA
  · have hx : 0 < x := by
      by_contra hx; push Not at hx
      have := mul_nonneg (neg_nonneg.2 hx) hyl
      nlinarith
    have hy : 0 < y := by
      by_contra hy; push Not at hy
      have := mul_nonneg (neg_nonneg.2 hy) hxl
      nlinarith
    have hδ : 0 < 1 - 2*l := by nlinarith
    obtain ⟨w, hw'⟩ : ∃ w : ℝ, (1 - 2*l)*w = x*y - l^(2:ℕ) :=
      ⟨(x*y - l^(2:ℕ))/(1 - 2*l), mul_div_cancel₀ _ (ne_of_gt hδ)⟩
    have hvw : x*y = l^(2:ℕ) + w*(1-2*l) := by linarith
    have hw0 : 0 ≤ w := by nlinarith
    have hw1 : w ≤ 1 := by nlinarith
    have gC : 0 ≤ Gf l α γ (2*(x*y + l*(1-l))) (x*y) := by
      have := hC w hw0 hw1
      rw [← hvw] at this
      have e : Gf l α γ (2*(x*y + l*(1-l))) (x*y) = l*(1-l) * (l*(1-l) + x*y) *
          (1/16 + α * (2 * (x*y + l*(1-l))) + γ * (x*y))
          - ((x*y + l*(1-l)) * (x*y - l*(1-l)) - (1 - 2*l) * (x*y))^(2:ℕ) := by
        simp only [Gf]; ring
      rw [e]; linarith
    have hu1 : 2*(x*y + l*(1-l)) ≤ x + y := by
      have h1 : 0 ≤ x*y - l^(2:ℕ) := by linarith
      have h2 : 0 ≤ (1-l)^(2:ℕ) - x*y := by linarith
      have h3 : (2*(x*y + l*(1-l)))^(2:ℕ) ≤ (x+y)^(2:ℕ) := by
        have := mul_nonneg h1 h2
        linarith [sq_nonneg (x - y)]
      exact (pow_le_pow_iff_left₀ (by linarith) (by linarith) two_ne_zero).1 h3
    exact Gf_conc _ _ _ _ _ _ _ hu1 hu2 gC gA

theorem avg_core_of_cert (l α γ x y : ℝ) (hl0 : 0 < l) (hl1 : l ≤ 1/2) (hC : avgCert l α γ)
    (hx0 : -l ≤ x) (hx1 : x ≤ 1 - l) (hy0 : -l ≤ y) (hy1 : y ≤ 1 - l) :
    ((x + y) * (x * y - l * (1 - l)) / 2 - (1 - 2 * l) * (x * y)) ^ 2
      ≤ l * (1 - l) * (l * (1 - l) + x * y) * (1/16 + α * (x + y) + γ * (x * y)) :=
  core_gen l α γ x y hl0 hl1 hx0 hx1 hy0 hy1 hC.1 hC.2.1 hC.2.2

end AvgCore

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (l α γ x y : ℝ) (hl0 : 0 < l) (hl1 : l ≤ 1/2) (hC : avgCert l α γ)
    (hx0 : -l ≤ x) (hx1 : x ≤ 1 - l) (hy0 : -l ≤ y) (hy1 : y ≤ 1 - l) :
    ((x + y) * (x * y - l * (1 - l)) / 2 - (1 - 2 * l) * (x * y)) ^ 2
      ≤ l * (1 - l) * (l * (1 - l) + x * y) * (1/16 + α * (x + y) + γ * (x * y)) :=
  PriorAgnosticAgg.AvgCore.avg_core_of_cert l α γ x y hl0 hl1 hC hx0 hx1 hy0 hy1
