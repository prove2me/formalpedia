-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_power_mean_small_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:29:02.811262+00:00
-- url     : https://prove2.me/submissions/8aab9147-da50-4653-9b2e-9801a509f1b0

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_71.hex_d4.Thm_PriorAgnosticAgg_RegGen_multiplier_certificate
import Theorems.hex_ef.hex_60.Thm_PriorAgnosticAgg_RegGen_ge_diag

universe u
namespace PriorAgnosticAgg

namespace PowMean01

noncomputable def gphi (x : ℝ) : ℝ := (1 - 2 * x) / (1 + 4 * x - 4 * x ^ 2)

lemma den_pos {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : 0 < 1 + 4 * x - 4 * x ^ 2 := by
  nlinarith [hx.1, hx.2]

lemma gphi_abs {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : |gphi x| ≤ 1 := by
  have hd := den_pos hx
  unfold gphi; rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_le]
  constructor <;> nlinarith [hx.1, hx.2]

lemma measurable_gphi : Measurable gphi := by
  unfold gphi; fun_prop

lemma b1_pos {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    0 ≤ -(32 * p ^ 6 - 160 * p ^ 5 + 312 * p ^ 4 - 296 * p ^ 3 + 136 * p ^ 2 - 24 * p - 1) / 4 := by
  have hq : 0 ≤ p * (1 - p) := mul_nonneg h0 (by linarith)
  nlinarith [mul_nonneg hq hq, mul_nonneg (mul_nonneg hq hq) hq, sq_nonneg (p - 1 / 2),
    mul_nonneg hq (sq_nonneg (p - 1 / 2)), mul_nonneg h0 hq, mul_nonneg (by linarith : (0:ℝ) ≤ 1 - p) hq,
    pow_nonneg h0 3, pow_nonneg h0 4, pow_nonneg h0 5]

lemma G1_nonneg (x₁ x₂ p : ℝ) (hp2 : p ^ 2 = x₁ * x₂) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hd : 0 ≤ x₁ + x₂ - 2 * p) (hL : x₁ + x₂ - 2 * p ≤ (1 - p) ^ 2) :
    0 ≤ (1 / 4 - (1 - p) ^ 2) * (1 + 4 * x₁ - 4 * x₁ ^ 2) * (1 + 4 * x₂ - 4 * x₂ ^ 2)
        + (1 - 2 * x₁) * (1 - x₁) * (1 + 4 * x₂ - 4 * x₂ ^ 2)
        + (1 - 2 * x₂) * (1 - x₂) * (1 + 4 * x₁ - 4 * x₁ ^ 2)  := by
  set d := x₁ + x₂ - 2 * p with hd_def
  set c0 := -(2 * p - 1) ^ 2 * (4 * p ^ 2 - 8 * p + 5) * (4 * p ^ 2 - 4 * p - 1) / 4 with hc0
  set c1 := 2 * (8 * p ^ 4 - 8 * p ^ 3 - 2 * p ^ 2 + 6 * p - 1) with hc1
  set c2 := 4 * p ^ 2 - 8 * p + 1 with hc2
  have e : (1 / 4 - (1 - p) ^ 2) * (1 + 4 * x₁ - 4 * x₁ ^ 2) * (1 + 4 * x₂ - 4 * x₂ ^ 2)
      + (1 - 2 * x₁) * (1 - x₁) * (1 + 4 * x₂ - 4 * x₂ ^ 2)
      + (1 - 2 * x₂) * (1 - x₂) * (1 + 4 * x₁ - 4 * x₁ ^ 2) = c0 + c1 * d + c2 * d ^ 2 := by
    rw [hd_def, hc0, hc1, hc2]
    linear_combination (16*p^4 - 32*p^3 + 16*p^2*x₁*x₂ - 16*p^2*x₁ - 16*p^2*x₂ + 52*p^2
      - 32*p*x₁*x₂ + 32*p*x₁ + 32*p*x₂ - 48*p + 28*x₁*x₂ - 32*x₁ - 32*x₂ + 38) * hp2
  rw [e]
  have h4 : 4 * p ^ 2 - 4 * p - 1 ≤ 0 := by nlinarith
  have hc0n : 0 ≤ c0 := by
    have := mul_nonneg (mul_nonneg (sq_nonneg (2 * p - 1))
      (by nlinarith : (0:ℝ) ≤ 4 * p ^ 2 - 8 * p + 5)) (neg_nonneg.2 h4)
    rw [hc0]; nlinarith
  set Lq := (1 - p) ^ 2 with hLq
  have hb1 : 0 ≤ c0 + c1 * Lq / 2 := by
    have := b1_pos hp0 hp1
    have e1 : c0 + c1 * Lq / 2 =
        -(32 * p ^ 6 - 160 * p ^ 5 + 312 * p ^ 4 - 296 * p ^ 3 + 136 * p ^ 2 - 24 * p - 1) / 4 := by
      rw [hc0, hc1, hLq]; ring
    rw [e1]; exact this
  have hb2 : 0 ≤ c0 + c1 * Lq + c2 * Lq ^ 2 := by
    have e2 : c0 + c1 * Lq + c2 * Lq ^ 2 =
        (2 * p ^ 2 - 2 * p + 1) * (p * (1 - p) * (10 - 8 * p ^ 2) + 1) / 4 := by
      rw [hc0, hc1, hc2, hLq]; ring
    rw [e2]
    have : 0 ≤ p * (1 - p) * (10 - 8 * p ^ 2) := by
      apply mul_nonneg (mul_nonneg hp0 (by linarith)); nlinarith
    have e3 : 2 * p ^ 2 - 2 * p + 1 = ((2 * p - 1) ^ 2 + 1) / 2 := by ring
    rw [e3]
    positivity
  -- Bernstein: Lq^2 * G = c0 (Lq-d)^2 + 2 b1 d (Lq-d) + b2 d^2
  have hB : Lq ^ 2 * (c0 + c1 * d + c2 * d ^ 2) =
      c0 * (Lq - d) ^ 2 + 2 * (c0 + c1 * Lq / 2) * d * (Lq - d) + (c0 + c1 * Lq + c2 * Lq ^ 2) * d ^ 2 := by
    ring
  rcases eq_or_lt_of_le (sq_nonneg (1 - p) : (0:ℝ) ≤ Lq) with hL0 | hLpos
  · have : d = 0 := le_antisymm (by linarith) hd
    rw [this]; simpa using hc0n
  · have hRHS : 0 ≤ c0 * (Lq - d) ^ 2 + 2 * (c0 + c1 * Lq / 2) * d * (Lq - d) +
        (c0 + c1 * Lq + c2 * Lq ^ 2) * d ^ 2 := by
      have hLd : 0 ≤ Lq - d := by linarith
      have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hb1) hd) hLd
      have := mul_nonneg hc0n (sq_nonneg (Lq - d))
      have := mul_nonneg hb2 (sq_nonneg d)
      linarith
    rw [← hB] at hRHS
    by_contra hneg
    push_neg at hneg
    have := mul_neg_of_pos_of_neg (pow_pos hLpos 2) hneg
    linarith


lemma geo_q1 {x₁ x₂ : ℝ} (h₁ : x₁ ∈ Set.Icc (0:ℝ) 1) (h₂ : x₂ ∈ Set.Icc (0:ℝ) 1) :
    (1 - Real.sqrt (x₁ * x₂)) ^ 2 ≤ 1 / 4 + gphi x₁ * (1 - x₁) + gphi x₂ * (1 - x₂) := by
  obtain ⟨a0, a1⟩ := h₁; obtain ⟨b0, b1⟩ := h₂
  set p := Real.sqrt (x₁ * x₂) with hp_def
  have hp2 : p ^ 2 = x₁ * x₂ := Real.sq_sqrt (mul_nonneg a0 b0)
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hp1 : p ≤ 1 := by rw [hp_def, Real.sqrt_le_one]; nlinarith
  have hd : 0 ≤ x₁ + x₂ - 2 * p := by
    have e : x₁ + x₂ - 2 * p = (Real.sqrt x₁ - Real.sqrt x₂) ^ 2 := by
      rw [hp_def, Real.sqrt_mul a0, sub_sq, Real.sq_sqrt a0, Real.sq_sqrt b0]; ring
    rw [e]; positivity
  have hL : x₁ + x₂ - 2 * p ≤ (1 - p) ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b1)]
  have D1 := den_pos ⟨a0, a1⟩; have D2 := den_pos ⟨b0, b1⟩
  set d := x₁ + x₂ - 2 * p with hd_def
  have key := G1_nonneg x₁ x₂ p hp2 hp0 hp1 hd hL
  have e2 : 1 / 4 + gphi x₁ * (1 - x₁) + gphi x₂ * (1 - x₂) - (1 - p) ^ 2 =
      ((1 / 4 - (1 - p) ^ 2) * (1 + 4 * x₁ - 4 * x₁ ^ 2) * (1 + 4 * x₂ - 4 * x₂ ^ 2)
        + (1 - 2 * x₁) * (1 - x₁) * (1 + 4 * x₂ - 4 * x₂ ^ 2)
        + (1 - 2 * x₂) * (1 - x₂) * (1 + 4 * x₁ - 4 * x₁ ^ 2)) /
        ((1 + 4 * x₁ - 4 * x₁ ^ 2) * (1 + 4 * x₂ - 4 * x₂ ^ 2)) := by
    unfold gphi; field_simp; ring
  have : 0 ≤ 1 / 4 + gphi x₁ * (1 - x₁) + gphi x₂ * (1 - x₂) - (1 - p) ^ 2 := by rw [e2]; positivity
  linarith


lemma arith_G (s d : ℝ) (hs0 : 0 ≤ s) (hs2 : s ≤ 2) (hd : 0 ≤ d) (hd1 : d ≤ s ^ 2 / 4)
    (hd2 : d ≤ (2 - s) ^ 2 / 4) :
    0 ≤ -(s - 1) ^ 2 * (s ^ 2 + 1) * (s ^ 2 - 2 * s - 1) / 4 +
      2 * (s ^ 4 - 2 * s ^ 3 + 6 * s ^ 2 - 4 * s + 3) * d - 4 * (s ^ 2 + 3) * d ^ 2 := by
  set c0 := -(s - 1) ^ 2 * (s ^ 2 + 1) * (s ^ 2 - 2 * s - 1) / 4 with hc0
  set c1 := 2 * (s ^ 4 - 2 * s ^ 3 + 6 * s ^ 2 - 4 * s + 3) with hc1
  have hc0n : 0 ≤ c0 := by
    have h : s ^ 2 - 2 * s - 1 ≤ 0 := by nlinarith
    have := mul_nonneg (mul_nonneg (sq_nonneg (s - 1)) (by positivity : (0:ℝ) ≤ s ^ 2 + 1)) (neg_nonneg.2 h)
    rw [hc0]; nlinarith
  -- chord bound for a concave quadratic on [0, L]
  have chord : ∀ L : ℝ, 0 ≤ L → d ≤ L → 0 ≤ c0 + c1 * L - 4 * (s ^ 2 + 3) * L ^ 2 →
      0 ≤ c0 + c1 * d - 4 * (s ^ 2 + 3) * d ^ 2 := by
    intro L hL0 hdL hGL
    rcases eq_or_lt_of_le hL0 with h | h
    · have : d = 0 := le_antisymm (by linarith) hd
      rw [this]; simpa using hc0n
    · have e : L * (c0 + c1 * d - 4 * (s ^ 2 + 3) * d ^ 2) =
          (L - d) * c0 + d * (c0 + c1 * L - 4 * (s ^ 2 + 3) * L ^ 2) + 4 * (s ^ 2 + 3) * L * d * (L - d) := by
        ring
      have hLd : 0 ≤ L - d := by linarith
      have h1 : 0 ≤ (L - d) * c0 := mul_nonneg hLd hc0n
      have h2 : 0 ≤ d * (c0 + c1 * L - 4 * (s ^ 2 + 3) * L ^ 2) := mul_nonneg hd hGL
      have h3 : 0 ≤ 4 * (s ^ 2 + 3) * L * d * (L - d) := by positivity
      have : 0 ≤ L * (c0 + c1 * d - 4 * (s ^ 2 + 3) * d ^ 2) := by rw [e]; linarith
      exact (mul_nonneg_iff_of_pos_left h).1 this
  rcases le_total s 1 with h1 | h1
  · refine chord (s ^ 2 / 4) (by positivity) hd1 ?_
    have e : c0 + c1 * (s ^ 2 / 4) - 4 * (s ^ 2 + 3) * (s ^ 2 / 4) ^ 2 =
        (s ^ 2 * (4 * s ^ 2 - 4 * s + 3) + 1) / 4 := by rw [hc0, hc1]; ring
    rw [e]
    have : 0 ≤ 4 * s ^ 2 - 4 * s + 3 := by nlinarith [sq_nonneg (2 * s - 1)]
    positivity
  · refine chord ((2 - s) ^ 2 / 4) (by positivity) hd2 ?_
    have e : c0 + c1 * ((2 - s) ^ 2 / 4) - 4 * (s ^ 2 + 3) * ((2 - s) ^ 2 / 4) ^ 2 =
        (4 * s ^ 4 - 12 * s ^ 3 - 5 * s ^ 2 + 40 * s - 23) / 4 := by rw [hc0, hc1]; ring
    rw [e]
    have ha : 0 ≤ s - 1 := by linarith
    have hb : 0 ≤ 2 - s := by linarith
    nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) ha, mul_nonneg (mul_nonneg ha hb) hb,
      mul_nonneg (mul_nonneg ha ha) ha, mul_nonneg (mul_nonneg hb hb) hb, sq_nonneg (s - 3 / 2)]

lemma arith_q0 {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    ((a + b) / 2) ^ 2 ≤ 1 / 4 - gphi a * a - gphi b * b := by
  obtain ⟨a0, a1⟩ := ha; obtain ⟨b0, b1⟩ := hb
  have D1 := den_pos ⟨a0, a1⟩; have D2 := den_pos ⟨b0, b1⟩
  have key := arith_G (a + b) ((a - b) ^ 2 / 4) (by linarith) (by linarith) (by positivity)
    (by nlinarith [mul_nonneg a0 b0]) (by nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b1)])
  have e1 : (1 / 4 - ((a + b) / 2) ^ 2) * (1 + 4 * a - 4 * a ^ 2) * (1 + 4 * b - 4 * b ^ 2)
      - (1 - 2 * a) * a * (1 + 4 * b - 4 * b ^ 2) - (1 - 2 * b) * b * (1 + 4 * a - 4 * a ^ 2) =
      -((a + b) - 1) ^ 2 * ((a + b) ^ 2 + 1) * ((a + b) ^ 2 - 2 * (a + b) - 1) / 4 +
      2 * ((a + b) ^ 4 - 2 * (a + b) ^ 3 + 6 * (a + b) ^ 2 - 4 * (a + b) + 3) * ((a - b) ^ 2 / 4) -
      4 * ((a + b) ^ 2 + 3) * ((a - b) ^ 2 / 4) ^ 2 := by ring
  have e2 : 1 / 4 - gphi a * a - gphi b * b - ((a + b) / 2) ^ 2 =
      ((1 / 4 - ((a + b) / 2) ^ 2) * (1 + 4 * a - 4 * a ^ 2) * (1 + 4 * b - 4 * b ^ 2)
        - (1 - 2 * a) * a * (1 + 4 * b - 4 * b ^ 2) - (1 - 2 * b) * b * (1 + 4 * a - 4 * a ^ 2)) /
        ((1 + 4 * a - 4 * a ^ 2) * (1 + 4 * b - 4 * b ^ 2)) := by
    unfold gphi; field_simp; ring
  have : 0 ≤ 1 / 4 - gphi a * a - gphi b * b - ((a + b) / 2) ^ 2 := by
    rw [e2, e1]; positivity
  linarith

lemma pt (p : ℝ) (hp : p ∈ Set.Ioc (0:ℝ) 1) {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ ((a ^ p + b ^ p) / 2) ^ (1 / p) ∧ ((a ^ p + b ^ p) / 2) ^ (1 / p) ≤ 1 ∧
    (((a ^ p + b ^ p) / 2) ^ (1 / p)) ^ 2 ≤ 1 / 4 - gphi a * a - gphi b * b ∧
    (1 - ((a ^ p + b ^ p) / 2) ^ (1 / p)) ^ 2 ≤ 1 / 4 + gphi a * (1 - a) + gphi b * (1 - b) := by
  obtain ⟨hp0, hp1⟩ := hp
  have hpne : p ≠ 0 := hp0.ne'
  obtain ⟨a0, a1⟩ := ha; obtain ⟨b0, b1⟩ := hb
  set A := (a ^ p + b ^ p) / 2 with hA
  have hap : 0 ≤ a ^ p := Real.rpow_nonneg a0 p
  have hbp : 0 ≤ b ^ p := Real.rpow_nonneg b0 p
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  set f := A ^ (1 / p) with hf
  have hf0 : 0 ≤ f := Real.rpow_nonneg hA0 _
  -- f ≤ arithmetic mean (concavity of x^p)
  have hconc := (Real.concaveOn_rpow hp0.le hp1).2 (Set.mem_Ici.2 a0) (Set.mem_Ici.2 b0)
    (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconc
  have hAm : A ≤ ((a + b) / 2) ^ p := by
    have e1 : (a + b) / 2 = 1 / 2 * a + 1 / 2 * b := by ring
    have e2 : (a ^ p + b ^ p) / 2 = 1 / 2 * a ^ p + 1 / 2 * b ^ p := by ring
    rw [hA, e1, e2]; exact hconc
  have hfM : f ≤ (a + b) / 2 := by
    have h := Real.rpow_le_rpow hA0 hAm (by positivity : (0:ℝ) ≤ 1 / p)
    rwa [one_div, Real.rpow_rpow_inv (by positivity) hpne, ← one_div] at h
  -- geometric mean ≤ f (AM-GM)
  have hg : Real.sqrt (a * b) ≤ f := by
    have hgp : (Real.sqrt (a * b)) ^ p ≤ A := by
      have e : (Real.sqrt (a * b)) ^ p = a ^ (p / 2) * b ^ (p / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_nonneg a0 b0), show (1 / 2 : ℝ) * p = p / 2 by ring,
          Real.mul_rpow a0 b0]
      have ea : a ^ p = (a ^ (p / 2)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul a0]; norm_num
      have eb : b ^ p = (b ^ (p / 2)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul b0]; norm_num
      rw [e, hA, ea, eb]
      nlinarith [sq_nonneg (a ^ (p / 2) - b ^ (p / 2))]
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (Real.sqrt_nonneg _) p) hgp (by positivity : (0:ℝ) ≤ 1 / p)
    rwa [one_div, Real.rpow_rpow_inv (Real.sqrt_nonneg _) hpne, ← one_div] at h
  have hf1 : f ≤ 1 := by linarith
  refine ⟨hf0, hf1, ?_, ?_⟩
  · have h1 : f ^ 2 ≤ ((a + b) / 2) ^ 2 := pow_le_pow_left₀ hf0 hfM 2
    exact h1.trans (arith_q0 ⟨a0, a1⟩ ⟨b0, b1⟩)
  · have h1 : 0 ≤ 1 - f := by linarith
    have h2 : 1 - f ≤ 1 - Real.sqrt (a * b) := by linarith
    have h3 : (1 - f) ^ 2 ≤ (1 - Real.sqrt (a * b)) ^ 2 := pow_le_pow_left₀ h1 h2 2
    exact h3.trans (geo_q1 ⟨a0, a1⟩ ⟨b0, b1⟩)

end PowMean01

theorem RegGen_power_mean_small_eq_aux (p : ℝ) (hp : p ∈ Set.Ioc (0:ℝ) 1) :
    RegGen.{u} (fun x₁ x₂ => ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p)) = ((1 / 4 : ℝ) : EReal) := by
  have hp0 : 0 ≤ p := hp.1.le
  refine le_antisymm ((RegGen_multiplier_certificate.{u}).1 _ PowMean01.gphi 1 ?_ ?_
    PowMean01.measurable_gphi (fun x hx => PowMean01.gphi_abs hx) ?_) ?_
  · intro a ha b hb
    obtain ⟨h0, h1, -, -⟩ := PowMean01.pt p hp ha hb
    exact ⟨h0, h1⟩
  · have hc1 : Continuous fun x : ℝ => x ^ p := Real.continuous_rpow_const hp0
    have hc2 : Continuous fun x : ℝ => x ^ (1 / p) := Real.continuous_rpow_const (by positivity)
    have : Continuous fun z : ℝ × ℝ => ((z.1 ^ p + z.2 ^ p) / 2) ^ (1 / p) :=
      hc2.comp (((hc1.comp continuous_fst).add (hc1.comp continuous_snd)).div_const 2)
    exact this.measurable
  · intro a ha b hb
    obtain ⟨-, -, h2, h3⟩ := PowMean01.pt p hp ha hb
    exact ⟨h2, h3⟩
  · have h := (RegGen_ge_diag.{u} (fun x₁ x₂ => ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p)) (1 / 2)
      ⟨by norm_num, by norm_num⟩).2
    have e : (((1 / 2 : ℝ) ^ p + (1 / 2) ^ p) / 2) ^ (1 / p) = 1 / 2 := by
      rw [show ((1 / 2 : ℝ) ^ p + (1 / 2) ^ p) / 2 = (1 / 2) ^ p by ring, one_div p,
        Real.rpow_rpow_inv (by norm_num) hp.1.ne']
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) h
    simp only [e]; norm_num

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (p : ℝ) (hp : p ∈ Set.Ioc (0:ℝ) 1) :
    RegGen.{u} (fun x₁ x₂ => ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p)) = ((1 / 4 : ℝ) : EReal) :=
  RegGen_power_mean_small_eq_aux.{u} p hp
