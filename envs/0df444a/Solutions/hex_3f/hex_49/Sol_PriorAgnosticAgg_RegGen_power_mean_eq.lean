-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_power_mean_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:23:00.304072+00:00
-- url     : https://prove2.me/submissions/66c62a91-7add-4d23-9cc4-97821f0757d4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_b2.hex_47.Thm_PriorAgnosticAgg_RegGen_quadratic_certificate

universe u
namespace PriorAgnosticAgg

namespace PowMean

lemma q4_pos (s : ℝ) : 0 < 7 * s ^ 4 - 10 * s ^ 3 + 9 * s ^ 2 - 4 * s + 1 := by
  nlinarith [sq_nonneg (s ^ 2 - 5 / 7 * s), sq_nonneg (s - 2 / 7), sq_nonneg (s ^ 2 - s), sq_nonneg (s - 1 / 2),
    sq_nonneg (s ^ 2 - 5 / 7 * s + 1 / 7)]

/-- `((a³+b³)/2)² ≤ (a²+b²-(a+b)/2+1/4)³` for all real `a, b`. -/
lemma cube_le (a b : ℝ) :
    ((a ^ 3 + b ^ 3) / 2) ^ 2 ≤ (a ^ 2 + b ^ 2 - (a + b) / 2 + 1 / 4) ^ 3 := by
  set s := a + b with hs
  set d := (a - b) ^ 2 / 4 with hd
  have e : (a ^ 2 + b ^ 2 - (a + b) / 2 + 1 / 4) ^ 3 - ((a ^ 3 + b ^ 3) / 2) ^ 2 =
      (s - 1) ^ 2 * (7 * s ^ 4 - 10 * s ^ 3 + 9 * s ^ 2 - 4 * s + 1) / 64 +
        3 * (s - 1) ^ 2 * (3 * s ^ 2 - 2 * s + 1) / 8 * d + 3 * (5 * s ^ 2 - 8 * s + 4) / 4 * d ^ 2 +
        8 * d ^ 3 := by
    rw [hs, hd]; ring
  have h0 := q4_pos s
  have h1 : 0 < 3 * s ^ 2 - 2 * s + 1 := by nlinarith [sq_nonneg (s - 1 / 3)]
  have h2 : 0 < 5 * s ^ 2 - 8 * s + 4 := by nlinarith [sq_nonneg (s - 4 / 5)]
  have hd0 : 0 ≤ d := by positivity
  have : 0 ≤ (a ^ 2 + b ^ 2 - (a + b) / 2 + 1 / 4) ^ 3 - ((a ^ 3 + b ^ 3) / 2) ^ 2 := by
    rw [e]; positivity
  linarith

lemma pt (p : ℝ) (hp : p ∈ Set.Icc (1:ℝ) 3) {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ ((a ^ p + b ^ p) / 2) ^ (1 / p) ∧ ((a ^ p + b ^ p) / 2) ^ (1 / p) ≤ 1 ∧
    (((a ^ p + b ^ p) / 2) ^ (1 / p)) ^ 2 ≤ (a - 1 / 4) ^ 2 + (b - 1 / 4) ^ 2 + 1 / 8 ∧
    (1 - ((a ^ p + b ^ p) / 2) ^ (1 / p)) ^ 2 ≤ (a - 3 / 4) ^ 2 + (b - 3 / 4) ^ 2 + 1 / 8 := by
  obtain ⟨hp1, hp3⟩ := hp
  obtain ⟨a0, a1⟩ := ha; obtain ⟨b0, b1⟩ := hb
  have hp0 : 0 < p := by linarith
  have hpne : p ≠ 0 := hp0.ne'
  set A := (a ^ p + b ^ p) / 2 with hA
  have hap : 0 ≤ a ^ p := Real.rpow_nonneg a0 p
  have hbp : 0 ≤ b ^ p := Real.rpow_nonneg b0 p
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  set f := A ^ (1 / p) with hf
  have hf0 : 0 ≤ f := Real.rpow_nonneg hA0 _
  -- lower: arithmetic mean ≤ f
  have hconv := (convexOn_rpow hp1).2 (Set.mem_Ici.2 a0) (Set.mem_Ici.2 b0)
    (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hm1 : ((a + b) / 2) ^ p ≤ A := by
    have e1 : (a + b) / 2 = 1 / 2 * a + 1 / 2 * b := by ring
    have e2 : (a ^ p + b ^ p) / 2 = 1 / 2 * a ^ p + 1 / 2 * b ^ p := by ring
    rw [hA, e1, e2]; exact hconv
  have hM1 : (a + b) / 2 ≤ f := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity : (0:ℝ) ≤ (a + b) / 2) p) hm1
      (by positivity : (0:ℝ) ≤ 1 / p)
    rwa [one_div, Real.rpow_rpow_inv (by positivity) hpne, ← one_div] at h
  -- upper: f ≤ cubic mean
  set B := (a ^ 3 + b ^ 3) / 2 with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hB1 : B ≤ 1 := by
    rw [hB]; nlinarith [pow_le_one₀ a0 a1 (n := 3), pow_le_one₀ b0 b1 (n := 3)]
  have hr : 1 ≤ 3 / p := by rw [le_div_iff₀ hp0]; linarith
  have hconv3 := (convexOn_rpow hr).2 (Set.mem_Ici.2 hap) (Set.mem_Ici.2 hbp)
    (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv3
  have ea : (a ^ p) ^ (3 / p) = a ^ 3 := by
    rw [← Real.rpow_mul a0, mul_div_cancel₀ _ hpne]; exact_mod_cast Real.rpow_natCast a 3
  have eb : (b ^ p) ^ (3 / p) = b ^ 3 := by
    rw [← Real.rpow_mul b0, mul_div_cancel₀ _ hpne]; exact_mod_cast Real.rpow_natCast b 3
  have hm3 : A ^ (3 / p) ≤ B := by
    have e2 : (a ^ p + b ^ p) / 2 = 1 / 2 * a ^ p + 1 / 2 * b ^ p := by ring
    rw [hA, hB, e2]; rw [ea, eb] at hconv3; linarith
  have efA : f = (A ^ (3 / p)) ^ (1 / 3 : ℝ) := by
    rw [hf, ← Real.rpow_mul hA0]; congr 1; field_simp
  have hfB : f ≤ B ^ (1 / 3 : ℝ) := by
    rw [efA]; exact Real.rpow_le_rpow (Real.rpow_nonneg hA0 _) hm3 (by norm_num)
  set m := B ^ (1 / 3 : ℝ) with hm
  have hm0 : 0 ≤ m := Real.rpow_nonneg hB0 _
  have hm1' : m ≤ 1 := Real.rpow_le_one hB0 hB1 (by norm_num)
  have hm3' : m ^ 3 = B := by
    rw [hm, ← Real.rpow_natCast, ← Real.rpow_mul hB0]; norm_num
  -- m² ≤ U²
  set U2 := a ^ 2 + b ^ 2 - (a + b) / 2 + 1 / 4 with hU2
  have hU0 : 0 ≤ U2 := by rw [hU2]; nlinarith [sq_nonneg (a - 1 / 4), sq_nonneg (b - 1 / 4)]
  have hc := cube_le a b
  rw [← hB, ← hU2, ← hm3'] at hc
  have hmU : m ^ 2 ≤ U2 := by
    have h6 : (m ^ 2) ^ 3 ≤ U2 ^ 3 := by
      have : (m ^ 2) ^ 3 = (m ^ 3) ^ 2 := by ring
      rw [this]; exact hc
    exact (pow_le_pow_iff_left₀ (by positivity) hU0 (by norm_num)).1 h6
  refine ⟨hf0, hfB.trans hm1', ?_, ?_⟩
  · have : f ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hf0 hfB 2
    calc f ^ 2 ≤ U2 := this.trans hmU
      _ = (a - 1 / 4) ^ 2 + (b - 1 / 4) ^ 2 + 1 / 8 := by rw [hU2]; ring
  · have hf1 : f ≤ 1 := hfB.trans hm1'
    have h1 : 0 ≤ 1 - f := by linarith
    have h2 : 1 - f ≤ 1 - (a + b) / 2 := by linarith
    have h3 : (1 - f) ^ 2 ≤ (1 - (a + b) / 2) ^ 2 := pow_le_pow_left₀ h1 h2 2
    have h4 : (1 - (a + b) / 2) ^ 2 ≤ (a - 3 / 4) ^ 2 + (b - 3 / 4) ^ 2 + 1 / 8 := by
      nlinarith [sq_nonneg (a - 1 / 2), sq_nonneg (b - 1 / 2), sq_nonneg (a - b)]
    exact h3.trans h4

end PowMean

theorem RegGen_power_mean_eq_aux (p : ℝ) (hp : p ∈ Set.Icc (1:ℝ) 3) :
    RegGen.{u} (fun x₁ x₂ => ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p)) = ((1 / 4 : ℝ) : EReal) := by
  have hp0 : 0 ≤ p := by linarith [hp.1]
  refine (RegGen_quadratic_certificate.{u}).1 _ ?_ ?_ ?_
  · intro a ha b hb
    obtain ⟨h0, h1, -, -⟩ := PowMean.pt p hp ha hb
    exact ⟨h0, h1⟩
  · have hc1 : Continuous fun x : ℝ => x ^ p := Real.continuous_rpow_const hp0
    have hc2 : Continuous fun x : ℝ => x ^ (1 / p) := Real.continuous_rpow_const (by positivity)
    have : Continuous fun z : ℝ × ℝ => ((z.1 ^ p + z.2 ^ p) / 2) ^ (1 / p) :=
      hc2.comp (((hc1.comp continuous_fst).add (hc1.comp continuous_snd)).div_const 2)
    exact this.measurable
  · intro a ha b hb
    obtain ⟨-, -, h2, h3⟩ := PowMean.pt p hp ha hb
    exact ⟨h2, h3⟩

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (p : ℝ) (hp : p ∈ Set.Icc (1:ℝ) 3) :
    RegGen.{u} (fun x₁ x₂ => ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p)) = ((1 / 4 : ℝ) : EReal) :=
  RegGen_power_mean_eq_aux.{u} p hp
