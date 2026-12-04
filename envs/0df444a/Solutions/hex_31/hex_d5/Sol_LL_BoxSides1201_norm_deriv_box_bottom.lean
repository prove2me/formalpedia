-- Prove2me | solution 1 for LL_BoxSides1201.norm_deriv_box_bottom
-- status  : ACCEPTED   (prove)
-- author  : @go6602
-- created : 2026-12-04T16:47:31.751105+00:00
-- url     : https://prove2.me/submissions/c4759ae3-3e95-4c5b-9cb2-097d57dd3f29

import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace BoxEM5Engine

open Complex

noncomputable section

/-! ### 1. Bernoulli polynomials `p1`..`p5` and uniform bound `|P5 x| ≤ 1 / 4800` -/

def p1 (u : ℝ) : ℝ := u - 1 / 2
def p2 (u : ℝ) : ℝ := (u ^ 2 - u + 1 / 6) / 2
def p3 (u : ℝ) : ℝ := (u ^ 3 - 3 / 2 * u ^ 2 + 1 / 2 * u) / 6
def p4 (u : ℝ) : ℝ := (u ^ 4 - 2 * u ^ 3 + u ^ 2 - 1 / 30) / 24
def p5 (u : ℝ) : ℝ := (u ^ 5 - 5 / 2 * u ^ 4 + 5 / 3 * u ^ 3 - 1 / 6 * u) / 120

def P5 (x : ℝ) : ℝ := p5 (x - (⌊x⌋ : ℝ))

lemma b5_nonpos_half {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) :
    u ^ 5 - 5 / 2 * u ^ 4 + 5 / 3 * u ^ 3 - 1 / 6 * u ≤ 0 := by
  have hfac : u ^ 5 - 5 / 2 * u ^ 4 + 5 / 3 * u ^ 3 - 1 / 6 * u =
      -u * (1 - u) * (1 / 2 - u) * (1 / 3 + u * (1 - u)) := by ring
  rw [hfac]
  have h1 : 0 ≤ 1 - u := by linarith
  have h2 : 0 ≤ 1 / 2 - u := by linarith
  have h3 : 0 ≤ u * (1 - u) * (1 / 2 - u) * (1 / 3 + u * (1 - u)) := by positivity
  linarith

lemma b5_add_bound_half {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) :
    0 ≤ (1 / 40 : ℝ) + (u ^ 5 - 5 / 2 * u ^ 4 + 5 / 3 * u ^ 3 - 1 / 6 * u) := by
  by_cases hq : u ≤ 1 / 4
  · have heq : (1 / 40 : ℝ) + (u ^ 5 - 5 / 2 * u ^ 4 + 5 / 3 * u ^ 3 - 1 / 6 * u) =
        (128 / 5 : ℝ) * ((1 / 4 : ℝ) - u) ^ 5 +
        (256 / 3 : ℝ) * u * ((1 / 4 : ℝ) - u) ^ 4 +
        (256 / 3 : ℝ) * u ^ 2 * ((1 / 4 : ℝ) - u) ^ 3 +
        (80 / 3 : ℝ) * u ^ 3 * ((1 / 4 : ℝ) - u) ^ 2 +
        (2 / 3 : ℝ) * u ^ 4 * ((1 / 4 : ℝ) - u) +
        (3 / 5 : ℝ) * u ^ 5 := by ring
    rw [heq]
    have h1 : 0 ≤ (1 / 4 : ℝ) - u := by linarith
    positivity
  · have hq' : 1 / 4 ≤ u := le_of_not_ge hq
    have heq : (1 / 40 : ℝ) + (u ^ 5 - 5 / 2 * u ^ 4 + 5 / 3 * u ^ 3 - 1 / 6 * u) =
        (3 / 5 : ℝ) * ((1 / 2 : ℝ) - u) ^ 5 +
        (16 / 3 : ℝ) * (u - (1 / 4 : ℝ)) * ((1 / 2 : ℝ) - u) ^ 4 +
        (136 / 3 : ℝ) * (u - (1 / 4 : ℝ)) ^ 2 * ((1 / 2 : ℝ) - u) ^ 3 +
        (320 / 3 : ℝ) * (u - (1 / 4 : ℝ)) ^ 3 * ((1 / 2 : ℝ) - u) ^ 2 +
        (272 / 3 : ℝ) * (u - (1 / 4 : ℝ)) ^ 4 * ((1 / 2 : ℝ) - u) +
        (128 / 5 : ℝ) * (u - (1 / 4 : ℝ)) ^ 5 := by ring
    rw [heq]
    have h1 : 0 ≤ u - (1 / 4 : ℝ) := by linarith
    have h2 : 0 ≤ (1 / 2 : ℝ) - u := by linarith
    positivity

lemma abs_P5_le (x : ℝ) : |P5 x| ≤ 1 / 4800 := by
  unfold P5 p5
  set u : ℝ := x - (⌊x⌋ : ℝ)
  have hu0 : 0 ≤ u := sub_nonneg.mpr (Int.floor_le x)
  have hu1 : u ≤ 1 := by linarith [Int.lt_floor_add_one x]
  have habs_b5 : |u ^ 5 - 5 / 2 * u ^ 4 + 5 / 3 * u ^ 3 - 1 / 6 * u| ≤ 1 / 40 := by
    by_cases hhalf : u ≤ 1 / 2
    · rw [abs_le]
      exact ⟨by linarith [b5_add_bound_half hu0 hhalf],
        by linarith [b5_nonpos_half hu0 hhalf]⟩
    · set v : ℝ := 1 - u
      have hv0 : 0 ≤ v := by linarith
      have hvh : v ≤ 1 / 2 := by linarith
      have hsym : u ^ 5 - 5 / 2 * u ^ 4 + 5 / 3 * u ^ 3 - 1 / 6 * u =
          -(v ^ 5 - 5 / 2 * v ^ 4 + 5 / 3 * v ^ 3 - 1 / 6 * v) := by
        dsimp only [v]; ring
      rw [hsym, abs_neg, abs_le]
      exact ⟨by linarith [b5_add_bound_half hv0 hvh],
        by linarith [b5_nonpos_half hv0 hvh]⟩
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 120)]
  linarith

lemma measurable_P5 : Measurable P5 := by
  unfold P5 p5
  have hfl : Measurable (fun x : ℝ => (⌊x⌋ : ℝ)) :=
    Monotone.measurable (fun _ _ h => Int.cast_le.mpr (Int.floor_mono h))
  have hu : Measurable (fun x : ℝ => x - (⌊x⌋ : ℝ)) := measurable_id.sub hfl
  exact ((((hu.pow_const 5).sub ((hu.pow_const 4).const_mul (5 / 2))).add
    ((hu.pow_const 3).const_mul (5 / 3))).sub (hu.const_mul (1 / 6))).div_const 120

/-! ### 2. Exact Order-5 Euler–Maclaurin continuation at `N = 1` for `LFunctionTrivChar₁ 1` -/

lemma hasDerivAt_ofReal_cpow_const (z : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ z) (z * (x : ℂ) ^ (z - 1)) x := by
  have h1 : HasDerivAt (fun w : ℂ => w ^ z) (z * (x : ℂ) ^ (z - 1)) (x : ℂ) := by
    simpa only [id_eq, mul_one] using
      (hasDerivAt_id (x : ℂ)).cpow_const (c := z) (Or.inl (by simp [hx]))
  exact h1.comp_ofReal

lemma ibp5_unit_step (s : ℂ) (hs1 : s ≠ 1) {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℂ) ^ (-s) + ((k + 1 : ℕ) : ℂ) ^ (-s)) / 2 -
      (((k + 1 : ℕ) : ℂ) ^ (1 - s) - (k : ℂ) ^ (1 - s)) / (1 - s) =
    ((-s) * ((k + 1 : ℕ) : ℂ) ^ (-s - 1) - (-s) * (k : ℂ) ^ (-s - 1)) / 12 -
    ((-s * (s + 1) * (s + 2)) * ((k + 1 : ℕ) : ℂ) ^ (-s - 3) -
      (-s * (s + 1) * (s + 2)) * (k : ℂ) ^ (-s - 3)) / 720 -
    (s * (s + 1) * (s + 2) * (s + 3) * (s + 4)) *
      ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (P5 x : ℂ) * (x : ℂ) ^ (-s - 5) := by
  have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hk_pos : ∀ x ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ), 0 < x := by
    intro x hx; rw [Set.uIcc_of_le hle] at hx
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith [hx.1]
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hp1_d : ∀ x : ℝ, HasDerivAt (fun t : ℝ => (p1 (t - (k : ℝ)) : ℂ)) (1 : ℂ) x := by
    intro x
    have hr : HasDerivAt (fun t : ℝ => p1 (t - (k : ℝ))) 1 x := by
      unfold p1
      simpa using ((hasDerivAt_id x).sub_const (k : ℝ)).sub_const (1 / 2 : ℝ)
    simpa using hr.ofReal_comp
  have hp2_d : ∀ x : ℝ, HasDerivAt (fun t : ℝ => (p2 (t - (k : ℝ)) : ℂ))
      (p1 (x - (k : ℝ)) : ℂ) x := by
    intro x
    have hr : HasDerivAt (fun t : ℝ => p2 (t - (k : ℝ))) (p1 (x - (k : ℝ))) x := by
      unfold p2 p1
      have hsub : HasDerivAt (fun t : ℝ => t - (k : ℝ)) 1 x := by
        simpa using (hasDerivAt_id x).sub_const (k : ℝ)
      exact ((((hsub.pow 2).fun_sub hsub).add_const (1 / 6 : ℝ)).div_const 2).congr_deriv (by ring)
    exact hr.ofReal_comp
  have hp3_d : ∀ x : ℝ, HasDerivAt (fun t : ℝ => (p3 (t - (k : ℝ)) : ℂ))
      (p2 (x - (k : ℝ)) : ℂ) x := by
    intro x
    have hr : HasDerivAt (fun t : ℝ => p3 (t - (k : ℝ))) (p2 (x - (k : ℝ))) x := by
      unfold p3 p2
      have hsub : HasDerivAt (fun t : ℝ => t - (k : ℝ)) 1 x := by
        simpa using (hasDerivAt_id x).sub_const (k : ℝ)
      exact ((((hsub.pow 3).fun_sub ((hsub.pow 2).const_mul (3 / 2 : ℝ))).fun_add
        (hsub.const_mul (1 / 2 : ℝ))).div_const 6).congr_deriv (by ring)
    exact hr.ofReal_comp
  have hp4_d : ∀ x : ℝ, HasDerivAt (fun t : ℝ => (p4 (t - (k : ℝ)) : ℂ))
      (p3 (x - (k : ℝ)) : ℂ) x := by
    intro x
    have hr : HasDerivAt (fun t : ℝ => p4 (t - (k : ℝ))) (p3 (x - (k : ℝ))) x := by
      unfold p4 p3
      have hsub : HasDerivAt (fun t : ℝ => t - (k : ℝ)) 1 x := by
        simpa using (hasDerivAt_id x).sub_const (k : ℝ)
      exact (((((hsub.pow 4).fun_sub ((hsub.pow 3).const_mul (2 : ℝ))).fun_add
        (hsub.pow 2)).sub_const (1 / 30 : ℝ)).div_const 24).congr_deriv (by ring)
    exact hr.ofReal_comp
  have hp5_d : ∀ x : ℝ, HasDerivAt (fun t : ℝ => (p5 (t - (k : ℝ)) : ℂ))
      (p4 (x - (k : ℝ)) : ℂ) x := by
    intro x
    have hr : HasDerivAt (fun t : ℝ => p5 (t - (k : ℝ))) (p4 (x - (k : ℝ))) x := by
      unfold p5 p4
      have hsub : HasDerivAt (fun t : ℝ => t - (k : ℝ)) 1 x := by
        simpa using (hasDerivAt_id x).sub_const (k : ℝ)
      exact (((((hsub.pow 5).fun_sub ((hsub.pow 4).const_mul (5 / 2 : ℝ))).fun_add
        ((hsub.pow 3).const_mul (5 / 3 : ℝ))).fun_sub
        (hsub.const_mul (1 / 6 : ℝ))).div_const 120).congr_deriv (by ring)
    exact hr.ofReal_comp
  have hcpow_cont : ∀ z : ℂ,
      ContinuousOn (fun t : ℝ => (t : ℂ) ^ z) (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
    intro z x hx
    exact (hasDerivAt_ofReal_cpow_const z (hk_pos x hx)).continuousAt.continuousWithinAt
  have hcpow_d : ∀ (z : ℂ), ∀ x ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ),
      HasDerivAt (fun t : ℝ => (t : ℂ) ^ z) (z * (x : ℂ) ^ (z - 1)) x :=
    fun z x hx => hasDerivAt_ofReal_cpow_const z (hk_pos x hx)
  have hint0 : ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (x : ℂ) ^ (-s) =
      (((k + 1 : ℕ) : ℂ) ^ (1 - s) - (k : ℂ) ^ (1 - s)) / (1 - s) := by
    have hd : ∀ x ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ),
        HasDerivAt (fun t : ℝ => (t : ℂ) ^ (1 - s) / (1 - s)) ((x : ℂ) ^ (-s)) x := by
      intro x hx
      have h := (hcpow_d (1 - s) x hx).div_const (1 - s)
      exact h.congr_deriv (by rw [show (1 : ℂ) - s - 1 = -s by ring]; field_simp [h1s])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcpow_cont (-s)).intervalIntegrable]
    simp only [Complex.ofReal_natCast]; ring
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => hp1_d x) (hcpow_d (-s))
    continuousOn_const.intervalIntegrable
    (continuousOn_const.mul (hcpow_cont (-s - 1))).intervalIntegrable
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => hp2_d x) (hcpow_d (-s - 1))
    (ContinuousOn.intervalIntegrable (fun x _ => (hp1_d x).continuousAt.continuousWithinAt))
    (continuousOn_const.mul (hcpow_cont (-s - 1 - 1))).intervalIntegrable
  have hibp3 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => hp3_d x) (hcpow_d (-s - 2))
    (ContinuousOn.intervalIntegrable (fun x _ => (hp2_d x).continuousAt.continuousWithinAt))
    (continuousOn_const.mul (hcpow_cont (-s - 2 - 1))).intervalIntegrable
  have hibp4 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => hp4_d x) (hcpow_d (-s - 3))
    (ContinuousOn.intervalIntegrable (fun x _ => (hp3_d x).continuousAt.continuousWithinAt))
    (continuousOn_const.mul (hcpow_cont (-s - 3 - 1))).intervalIntegrable
  have hibp5 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => hp5_d x) (hcpow_d (-s - 4))
    (ContinuousOn.intervalIntegrable (fun x _ => (hp4_d x).continuousAt.continuousWithinAt))
    (continuousOn_const.mul (hcpow_cont (-s - 4 - 1))).intervalIntegrable
  have h1c : ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ),
      (p1 (x - (k : ℝ)) : ℂ) * (-s * (x : ℂ) ^ (-s - 1)) =
      (-s) * ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (p1 (x - (k : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => by ring
  have h2c : ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ),
      (p2 (x - (k : ℝ)) : ℂ) * ((-s - 1) * (x : ℂ) ^ (-s - 1 - 1)) =
      (-s - 1) * ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (p2 (x - (k : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => by
      rw [show -s - 1 - 1 = -s - 2 by ring]; ring
  have h3c : ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ),
      (p3 (x - (k : ℝ)) : ℂ) * ((-s - 2) * (x : ℂ) ^ (-s - 2 - 1)) =
      (-s - 2) * ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (p3 (x - (k : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 3) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => by
      rw [show -s - 2 - 1 = -s - 3 by ring]; ring
  have h4c : ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ),
      (p4 (x - (k : ℝ)) : ℂ) * ((-s - 3) * (x : ℂ) ^ (-s - 3 - 1)) =
      (-s - 3) * ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (p4 (x - (k : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 4) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => by
      rw [show -s - 3 - 1 = -s - 4 by ring]; ring
  have h5c : ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ),
      (p5 (x - (k : ℝ)) : ℂ) * ((-s - 4) * (x : ℂ) ^ (-s - 4 - 1)) =
      (-s - 4) * ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (p5 (x - (k : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 5) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => by
      rw [show -s - 4 - 1 = -s - 5 by ring]; ring
  have hp5_ae : ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (p5 (x - (k : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 5) =
      ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (P5 x : ℂ) * (x : ℂ) ^ (-s - 5) := by
    apply intervalIntegral.integral_congr_ae
    have hne : ∀ᵐ x : ℝ ∂MeasureTheory.volume, x ≠ ((k + 1 : ℕ) : ℝ) := by
      rw [MeasureTheory.ae_iff]; simp
    filter_upwards [hne] with x hxne hxmem
    rw [Set.uIoc_of_le hle] at hxmem
    have hlt : x < ((k + 1 : ℕ) : ℝ) := lt_of_le_of_ne hxmem.2 hxne
    have hfl : ⌊x⌋ = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by push_cast; linarith [hxmem.1], by push_cast at hlt ⊢; linarith⟩
    simp only [P5, hfl, Int.cast_natCast]
  have hdiff1 : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
  have hdiff0 : (k : ℝ) - (k : ℝ) = 0 := sub_self _
  simp only [one_mul, hint0, h1c, h2c, h3c, h4c, h5c, hp5_ae, hdiff1, hdiff0,
    Complex.ofReal_natCast] at hibp1 hibp2 hibp3 hibp4 hibp5
  have hp1_1 : (p1 1 : ℂ) = 1 / 2 := by unfold p1; push_cast; norm_num
  have hp1_0 : (p1 0 : ℂ) = -1 / 2 := by unfold p1; push_cast; norm_num
  have hp2_1 : (p2 1 : ℂ) = 1 / 12 := by unfold p2; push_cast; norm_num
  have hp2_0 : (p2 0 : ℂ) = 1 / 12 := by unfold p2; push_cast; norm_num
  have hp3_1 : (p3 1 : ℂ) = 0 := by unfold p3; push_cast; norm_num
  have hp3_0 : (p3 0 : ℂ) = 0 := by unfold p3; push_cast; norm_num
  have hp4_1 : (p4 1 : ℂ) = -1 / 720 := by unfold p4; push_cast; norm_num
  have hp4_0 : (p4 0 : ℂ) = -1 / 720 := by unfold p4; push_cast; norm_num
  have hp5_1 : (p5 1 : ℂ) = 0 := by unfold p5; push_cast; norm_num
  have hp5_0 : (p5 0 : ℂ) = 0 := by unfold p5; push_cast; norm_num
  rw [hp1_1, hp1_0] at hibp1
  rw [hp2_1, hp2_0] at hibp2
  rw [hp3_1, hp3_0] at hibp3
  rw [hp4_1, hp4_0] at hibp4
  rw [hp5_1, hp5_0] at hibp5
  linear_combination -hibp1 + (-s) * hibp2 - (-s) * (-s - 1) * hibp3 +
    (-s) * (-s - 1) * (-s - 2) * hibp4 - (-s) * (-s - 1) * (-s - 2) * (-s - 3) * hibp5

def Qpoly (s : ℂ) : ℂ := 1 + (s - 1) * (1 / 2 + s / 12 - s * (s + 1) * (s + 2) / 720)
def dQpoly (s : ℂ) : ℂ := 151 / 360 + 61 / 360 * s - 1 / 120 * s ^ 2 - 1 / 180 * s ^ 3
def P6poly (s : ℂ) : ℂ := (s - 1) * s * (s + 1) * (s + 2) * (s + 3) * (s + 4)
def dP6poly (s : ℂ) : ℂ :=
  6 * s ^ 5 + 45 * s ^ 4 + 100 * s ^ 3 + 45 * s ^ 2 - 52 * s - 24

def I5 (s : ℂ) : ℂ := ∫ x in Set.Ioi (1 : ℝ), (P5 x : ℂ) * (x : ℂ) ^ (-s - 5)
def gEM1 (s : ℂ) : ℂ := Qpoly s - P6poly s * I5 s

lemma integrableOn_P5_cpow {s : ℂ} (hs : 0 < s.re) :
    MeasureTheory.IntegrableOn (fun x : ℝ => (P5 x : ℂ) * (x : ℂ) ^ (-s - 5))
      (Set.Ioi (1 : ℝ)) MeasureTheory.volume := by
  have hdom : MeasureTheory.IntegrableOn (fun x : ℝ => x ^ (-5 : ℝ))
      (Set.Ioi (1 : ℝ)) MeasureTheory.volume :=
    (integrableOn_Ioi_rpow_iff (by norm_num : (0 : ℝ) < 1)).mpr (by norm_num)
  refine hdom.mono' ?_ ?_
  · have hP : Measurable (fun x : ℝ => (P5 x : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp measurable_P5
    have hpow : MeasureTheory.AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ (-s - 5))
        (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) := by
      refine ContinuousOn.aestronglyMeasurable (fun x hx => ?_) measurableSet_Ioi
      exact (hasDerivAt_ofReal_cpow_const (-s - 5) (lt_trans zero_lt_one hx)).continuousAt.continuousWithinAt
    exact hP.aestronglyMeasurable.mul hpow
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : 1 ≤ x := (Set.mem_Ioi.mp hx).le
    have hx_pos : 0 < x := lt_trans zero_lt_one hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
    have hre : (-s - 5).re ≤ -5 := by simp; linarith
    have hpow_le : x ^ (-s - 5).re ≤ x ^ (-5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hre
    have hP_le : |P5 x| ≤ 1 := le_trans (abs_P5_le x) (by norm_num)
    calc |P5 x| * x ^ (-s - 5).re ≤ 1 * x ^ (-5 : ℝ) :=
          mul_le_mul hP_le hpow_le (Real.rpow_nonneg hx_pos.le _) zero_le_one
      _ = x ^ (-5 : ℝ) := one_mul _

lemma gEM1_eq_LFunctionTrivChar₁_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    DirichletCharacter.LFunctionTrivChar₁ 1 s = gEM1 s := by
  have hs1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at hs; linarith
  have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs; linarith
  rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1,
    DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq,
    zeta_eq_tsum_one_div_nat_cpow hs]
  have hsum_shift : ∑' n : ℕ, 1 / (n : ℂ) ^ s = ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-s) := by
    have hsumm := Complex.summable_one_div_nat_cpow.mpr hs
    rw [← hsumm.sum_add_tsum_nat_add 1, Finset.sum_range_one]
    simp only [Nat.cast_zero, Complex.zero_cpow hs0, div_zero, zero_add]
    congr 1; ext n; rw [one_div, ← Complex.cpow_neg]
  rw [hsum_shift]
  have hsumm : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-s)) := by
    have h := (Complex.summable_one_div_nat_cpow.mpr hs).comp_injective (add_left_injective 1)
    exact h.congr fun n => by simp [one_div, Complex.cpow_neg]
  let main1 : ℂ := 1 / 2 + 1 / (s - 1) + s / 12 - s * (s + 1) * (s + 2) / 720
  have htel : ∀ M : ℕ, 1 ≤ M →
      (∑ n ∈ Finset.range M, ((n + 1 : ℕ) : ℂ) ^ (-s)) =
        main1 -
        ((M : ℂ) ^ (1 - s) / (s - 1) - (M : ℂ) ^ (-s) / 2 +
          (s / 12) * (M : ℂ) ^ (-s - 1) - (s * (s + 1) * (s + 2) / 720) * (M : ℂ) ^ (-s - 3)) -
        (s * (s + 1) * (s + 2) * (s + 3) * (s + 4)) *
          ∫ x in (1 : ℝ)..(M : ℝ), (P5 x : ℂ) * (x : ℂ) ^ (-s - 5) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base =>
      simp only [Finset.sum_range_one, zero_add, Nat.cast_one,
        Complex.one_cpow, intervalIntegral.integral_same, mul_zero, sub_zero, main1]
      ring
    | succ m hm ih =>
      rw [Finset.sum_range_succ, ih]
      have hint_split : ∫ x in (1 : ℝ)..((m + 1 : ℕ) : ℝ), (P5 x : ℂ) * (x : ℂ) ^ (-s - 5) =
          (∫ x in (1 : ℝ)..(m : ℝ), (P5 x : ℂ) * (x : ℂ) ^ (-s - 5)) +
          (∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), (P5 x : ℂ) * (x : ℂ) ^ (-s - 5)) := by
        have hint_all := integrableOn_P5_cpow (by linarith : 0 < s.re)
        have h1 : IntervalIntegrable (fun x : ℝ => (P5 x : ℂ) * (x : ℂ) ^ (-s - 5))
            MeasureTheory.volume 1 (m : ℝ) := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by exact_mod_cast hm)]
          exact hint_all.mono_set (fun x hx => hx.1)
        have h2 : IntervalIntegrable (fun x : ℝ => (P5 x : ℂ) * (x : ℂ) ^ (-s - 5))
            MeasureTheory.volume (m : ℝ) ((m + 1 : ℕ) : ℝ) := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by push_cast; linarith)]
          exact hint_all.mono_set (fun x hx => lt_of_le_of_lt (by exact_mod_cast hm) hx.1)
        exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
      rw [hint_split]
      have hstep := ibp5_unit_step s hs1 hm
      have hdiv : ∀ a : ℂ, a / (1 - s) = -(a / (s - 1)) := fun a => by
        rw [show (1 : ℂ) - s = -(s - 1) by ring, div_neg]
      rw [hdiv] at hstep
      linear_combination hstep
  have hpow_lim : ∀ a : ℂ, a.re < 0 →
      Filter.Tendsto (fun M : ℕ => (M : ℂ) ^ a) Filter.atTop (nhds 0) := by
    intro a ha
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Filter.Tendsto (fun M : ℕ => (M : ℝ) ^ a.re) Filter.atTop (nhds 0) := by
      have ht := tendsto_rpow_neg_atTop (by linarith : 0 < -a.re)
      simp only [neg_neg] at ht
      exact ht.comp tendsto_natCast_atTop_atTop
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    exact (Complex.norm_natCast_cpow_of_pos (by omega : 0 < M) a).symm
  have hbnd_tend : Filter.Tendsto (fun M : ℕ =>
      (M : ℂ) ^ (1 - s) / (s - 1) - (M : ℂ) ^ (-s) / 2 +
      (s / 12) * (M : ℂ) ^ (-s - 1) - (s * (s + 1) * (s + 2) / 720) * (M : ℂ) ^ (-s - 3))
      Filter.atTop (nhds 0) := by
    have h1 := (hpow_lim (1 - s) (by simp; linarith)).div_const (s - 1)
    have h2 := (hpow_lim (-s) (by simp; linarith)).div_const 2
    have h3 := (hpow_lim (-s - 1) (by simp; linarith)).const_mul (s / 12)
    have h4 := (hpow_lim (-s - 3) (by simp; linarith)).const_mul (s * (s + 1) * (s + 2) / 720)
    simpa using ((h1.sub h2).add h3).sub h4
  have hint_tend : Filter.Tendsto (fun M : ℕ =>
      ∫ x in (1 : ℝ)..(M : ℝ), (P5 x : ℂ) * (x : ℂ) ^ (-s - 5))
      Filter.atTop (nhds (I5 s)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi (1 : ℝ)
      (integrableOn_P5_cpow (by linarith)) tendsto_natCast_atTop_atTop
  have hzeta_eq : ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-s) =
      main1 - (s * (s + 1) * (s + 2) * (s + 3) * (s + 4)) * I5 s := by
    have hrhs : Filter.Tendsto (fun M : ℕ => ∑ n ∈ Finset.range M, ((n + 1 : ℕ) : ℂ) ^ (-s))
        Filter.atTop (nhds (main1 - (s * (s + 1) * (s + 2) * (s + 3) * (s + 4)) * I5 s)) := by
      have h1 := ((tendsto_const_nhds (x := main1)).sub hbnd_tend).sub
        (hint_tend.const_mul (s * (s + 1) * (s + 2) * (s + 3) * (s + 4)))
      simp only [sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      exact (htel M hM).symm
    exact tendsto_nhds_unique hsumm.hasSum.tendsto_sum_nat hrhs
  rw [hzeta_eq]
  have hs1_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  unfold gEM1 Qpoly P6poly
  dsimp only [main1]
  field_simp [hs1_ne]
  ring

lemma hasDerivAt_I5 {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt I5
      (∫ x in Set.Ioi (1 : ℝ), (P5 x : ℂ) * ((x : ℂ) ^ (-s - 5) * (-(Real.log x : ℂ)))) s := by
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))
  let F : ℂ → ℝ → ℂ := fun z x => (P5 x : ℂ) * (x : ℂ) ^ (-z - 5)
  let F' : ℂ → ℝ → ℂ := fun z x => (P5 x : ℂ) * ((x : ℂ) ^ (-z - 5) * (-(Real.log x : ℂ)))
  let bound : ℝ → ℝ := fun x => x ^ (-4 : ℝ)
  have hε : 0 < s.re / 2 := by linarith
  have hball_mem : Metric.ball s (s.re / 2) ∈ nhds s := Metric.ball_mem_nhds s hε
  have hball_re : ∀ z ∈ Metric.ball s (s.re / 2), 0 < z.re := by
    intro z hz
    have h1 : |z.re - s.re| ≤ ‖z - s‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - s)
    have h2 : ‖z - s‖ < s.re / 2 := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hz
    linarith [(abs_le.mp (le_trans h1 h2.le)).1]
  have hF_meas : ∀ᶠ z in nhds s, MeasureTheory.AEStronglyMeasurable (F z) μ := by
    filter_upwards [hball_mem] with z hz
    exact (integrableOn_P5_cpow (hball_re z hz)).aestronglyMeasurable
  have hF_int : MeasureTheory.Integrable (F s) μ := integrableOn_P5_cpow hs
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' s) μ := by
    have hP : Measurable (fun x : ℝ => (P5 x : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp measurable_P5
    have hrest : MeasureTheory.AEStronglyMeasurable
        (fun x : ℝ => (x : ℂ) ^ (-s - 5) * (-(Real.log x : ℂ))) μ := by
      refine ContinuousOn.aestronglyMeasurable (fun x hx => ?_) measurableSet_Ioi
      have hx_pos : 0 < x := lt_trans zero_lt_one hx
      have h1 := (hasDerivAt_ofReal_cpow_const (-s - 5) hx_pos).continuousAt
      have h2 := (Complex.continuous_ofReal.continuousAt.comp
        (Real.continuousAt_log (ne_of_gt hx_pos))).neg
      exact (h1.fun_mul h2).continuousWithinAt
    exact hP.aestronglyMeasurable.mul hrest
  have hbound : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball s (s.re / 2), ‖F' z x‖ ≤ bound x := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx z hz
    have hx1 : 1 ≤ x := (Set.mem_Ioi.mp hx).le
    have hx_pos : 0 < x := lt_trans zero_lt_one hx
    have hz_pos : 0 < z.re := hball_re z hz
    simp only [F', bound, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, abs_of_nonneg (Real.log_nonneg hx1)]
    have hP_le : |P5 x| ≤ 1 := le_trans (abs_P5_le x) (by norm_num)
    have hre : (-z - 5).re ≤ -5 := by simp; linarith
    have hpow : x ^ (-z - 5).re ≤ x ^ (-5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hre
    have hlog : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx_pos]
    have hmul : x ^ (-5 : ℝ) * x = x ^ (-4 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one x]
      rw [← Real.rpow_add hx_pos]; norm_num
    calc |P5 x| * (x ^ (-z - 5).re * Real.log x)
        ≤ 1 * (x ^ (-5 : ℝ) * x) := by
          apply mul_le_mul hP_le
          · exact mul_le_mul hpow hlog (Real.log_nonneg hx1) (Real.rpow_nonneg hx_pos.le _)
          · exact mul_nonneg (Real.rpow_nonneg hx_pos.le _) (Real.log_nonneg hx1)
          · norm_num
      _ = x ^ (-4 : ℝ) := by rw [one_mul, hmul]
  have hbound_int : MeasureTheory.Integrable bound μ :=
    (integrableOn_Ioi_rpow_iff (by norm_num : (0 : ℝ) < 1)).mpr (by norm_num)
  have hdiff : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball s (s.re / 2), HasDerivAt (fun w => F w x) (F' z x) z := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx z _
    have hx_pos : 0 < x := lt_trans zero_lt_one hx
    have hx_ne : (x : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hx_pos)
    have hlogC : Complex.log (x : ℂ) = (Real.log x : ℂ) := (Complex.ofReal_log hx_pos.le).symm
    have hexp_eq : (fun w : ℂ => (x : ℂ) ^ (-w - 5)) =
        (fun w : ℂ => Complex.exp ((-w - 5) * (Real.log x : ℂ))) := by
      funext w; rw [Complex.cpow_def_of_ne_zero hx_ne, hlogC, mul_comm]
    have h1 : HasDerivAt (fun w : ℂ => (x : ℂ) ^ (-w - 5))
        ((x : ℂ) ^ (-z - 5) * (-(Real.log x : ℂ))) z := by
      rw [hexp_eq]
      have hd := (((hasDerivAt_id z).fun_neg.sub_const 5).mul_const (Real.log x : ℂ)).cexp
      have hd2 : HasDerivAt (fun w : ℂ => Complex.exp ((-w - 5) * (Real.log x : ℂ)))
          (Complex.exp ((-z - 5) * (Real.log x : ℂ)) * (-(Real.log x : ℂ))) z :=
        hd.congr_deriv (by simp only [id_eq]; ring)
      have hcp : Complex.exp ((-z - 5) * (Real.log x : ℂ)) = (x : ℂ) ^ (-z - 5) := by
        rw [Complex.cpow_def_of_ne_zero hx_ne, hlogC, mul_comm]
      rw [hcp] at hd2
      exact hd2
    exact h1.const_mul (P5 x : ℂ)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hball_mem hF_meas hF_int hF'_meas hbound hbound_int hdiff).2

lemma hasDerivAt_Qpoly (s : ℂ) : HasDerivAt Qpoly (dQpoly s) s := by
  have heq : Qpoly = fun z =>
      1 + (z - 1) * (1 / 2 + z / 12 - z * (z + 1) * (z + 2) / 720) := rfl
  rw [heq]
  have h1 : HasDerivAt (fun z : ℂ => z - 1) 1 s := (hasDerivAt_id s).sub_const 1
  have h2 : HasDerivAt (fun z : ℂ => 1 / 2 + z / 12 - z * (z + 1) * (z + 2) / 720)
      (1 / 12 - ((1 * (s + 1) + s * 1) * (s + 2) + s * (s + 1) * 1) / 720) s := by
    have ha : HasDerivAt (fun z : ℂ => 1 / 2 + z / 12) (0 + 1 / 12) s :=
      (hasDerivAt_const s (1 / 2 : ℂ)).fun_add ((hasDerivAt_id s).div_const 12)
    have hb : HasDerivAt (fun z : ℂ => z * (z + 1) * (z + 2) / 720)
        (((1 * (s + 1) + s * 1) * (s + 2) + s * (s + 1) * 1) / 720) s :=
      (((hasDerivAt_id s).fun_mul ((hasDerivAt_id s).add_const 1)).fun_mul
        ((hasDerivAt_id s).add_const 2)).div_const 720
    exact (ha.fun_sub hb).congr_deriv (by ring)
  exact ((hasDerivAt_const s (1 : ℂ)).fun_add (h1.fun_mul h2)).congr_deriv
    (by unfold dQpoly; ring)

lemma hasDerivAt_P6poly (s : ℂ) : HasDerivAt P6poly (dP6poly s) s := by
  have heq : P6poly = fun z =>
      z ^ 6 + 9 * z ^ 5 + 25 * z ^ 4 + 15 * z ^ 3 - 26 * z ^ 2 - 24 * z := by
    funext z; unfold P6poly; ring
  rw [heq]
  have hp2 : HasDerivAt (fun z : ℂ => z ^ 2) (2 * s ^ 1) s := by simpa using hasDerivAt_pow 2 s
  have hp3 : HasDerivAt (fun z : ℂ => z ^ 3) (3 * s ^ 2) s := by simpa using hasDerivAt_pow 3 s
  have hp4 : HasDerivAt (fun z : ℂ => z ^ 4) (4 * s ^ 3) s := by simpa using hasDerivAt_pow 4 s
  have hp5 : HasDerivAt (fun z : ℂ => z ^ 5) (5 * s ^ 4) s := by simpa using hasDerivAt_pow 5 s
  have hp6 : HasDerivAt (fun z : ℂ => z ^ 6) (6 * s ^ 5) s := by simpa using hasDerivAt_pow 6 s
  exact (((((hp6.fun_add (hp5.const_mul 9)).fun_add (hp4.const_mul 25)).fun_add
    (hp3.const_mul 15)).fun_sub (hp2.const_mul 26)).fun_sub
    ((hasDerivAt_id s).const_mul 24)).congr_deriv (by unfold dP6poly; ring)

lemma hasDerivAt_gEM1 {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt gEM1
      (dQpoly s - (dP6poly s * I5 s +
        P6poly s * ∫ x in Set.Ioi (1 : ℝ),
          (P5 x : ℂ) * ((x : ℂ) ^ (-s - 5) * (-(Real.log x : ℂ))))) s :=
  (hasDerivAt_Qpoly s).fun_sub ((hasDerivAt_P6poly s).fun_mul (hasDerivAt_I5 hs))

lemma LFunctionTrivChar₁_eq_gEM1 {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunctionTrivChar₁ 1 s = gEM1 s := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    show 0 < (a • x + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hx' : 0 < x.re := hx
    have hy' : 0 < y.re := hy
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · nlinarith only [ha', hb, hx', hy']
  have hA1 : AnalyticOnNhd ℂ (DirichletCharacter.LFunctionTrivChar₁ 1) U :=
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).differentiableOn.analyticOnNhd hU_open
  have hdiff2 : DifferentiableOn ℂ gEM1 U :=
    fun z hz => (hasDerivAt_gEM1 hz).differentiableAt.differentiableWithinAt
  have hA2 : AnalyticOnNhd ℂ gEM1 U := hdiff2.analyticOnNhd hU_open
  have h2U : (2 : ℂ) ∈ U := by show (0 : ℝ) < (2 : ℂ).re; norm_num
  have hev : DirichletCharacter.LFunctionTrivChar₁ 1 =ᶠ[nhds (2 : ℂ)] gEM1 := by
    filter_upwards [Metric.ball_mem_nhds (2 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
    have h1 : |z.re - 2| ≤ ‖z - 2‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - 2)
    have h2 : ‖z - 2‖ < 1 / 2 := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hz
    have hre : 1 < z.re := by linarith [(abs_le.mp (le_trans h1 h2.le)).1]
    exact gEM1_eq_LFunctionTrivChar₁_of_one_lt_re hre
  exact hA1.eqOn_of_preconnected_of_eventuallyEq hA2 hU_conv.isPreconnected h2U hev hs

lemma deriv_LFunctionTrivChar₁_eq_gEM1' {s : ℂ} (hs : 0 < s.re) :
    deriv (DirichletCharacter.LFunctionTrivChar₁ 1) s =
      dQpoly s - (dP6poly s * I5 s +
        P6poly s * ∫ x in Set.Ioi (1 : ℝ),
          (P5 x : ℂ) * ((x : ℂ) ^ (-s - 5) * (-(Real.log x : ℂ)))) := by
  have hU_open : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hev : DirichletCharacter.LFunctionTrivChar₁ 1 =ᶠ[nhds s] gEM1 := by
    filter_upwards [hU_open.mem_nhds hs] with z hz
    exact LFunctionTrivChar₁_eq_gEM1 hz
  rw [hev.deriv_eq, (hasDerivAt_gEM1 hs).deriv]

/-! ### 3. Exact improper integral bounds for `I5` and `I5'` -/

lemma integral_Ioi_rpow_one {a : ℝ} (ha : 1 < a) :
    ∫ x in Set.Ioi (1 : ℝ), x ^ (-a - 1) = 1 / a := by
  rw [integral_Ioi_rpow_of_lt (by linarith : -a - 1 < -1) zero_lt_one]
  rw [Real.one_rpow, show -a - 1 + 1 = -a by ring]
  have ha0 : a ≠ 0 := by linarith
  field_simp [ha0]

lemma integral_Ioi_log_mul_rpow_one {a : ℝ} (ha : 2 < a) :
    ∫ x in Set.Ioi (1 : ℝ), Real.log x * x ^ (-a - 1) = 1 / a ^ 2 := by
  let F : ℝ → ℝ := fun x => -(Real.log x / a + 1 / a ^ 2) * x ^ (-a)
  have ha0 : a ≠ 0 := by linarith
  have hFd : ∀ x ∈ Set.Ici (1 : ℝ), HasDerivAt F (Real.log x * x ^ (-a - 1)) x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hx_ne : x ≠ 0 := hx_pos.ne'
    have hlog : HasDerivAt (fun t : ℝ => -(Real.log t / a + 1 / a ^ 2)) (-(x⁻¹ / a)) x := by
      have h1 := ((Real.hasDerivAt_log hx_ne).div_const a).add_const (1 / a ^ 2)
      exact h1.neg
    have hpow : HasDerivAt (fun t : ℝ => t ^ (-a)) (-a * x ^ (-a - 1)) x := by
      simpa using Real.hasDerivAt_rpow_const (p := -a) (Or.inl hx_ne)
    have hprod := hlog.fun_mul hpow
    exact hprod.congr_deriv (by
      have hmul : x⁻¹ * x ^ (-a) = x ^ (-a - 1) := by
        rw [← Real.rpow_neg_one x, ← Real.rpow_add hx_pos]; congr 1; ring
      have hmul' : -(x⁻¹ / a) * x ^ (-a) = -(x ^ (-a - 1) / a) := by
        rw [← hmul]; ring
      rw [hmul']
      field_simp [ha0]
      ring)
  have hF_tend : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun x : ℝ => (1 / a) * x ^ (1 - a) + (1 / a ^ 2) * x ^ (-a))
        Filter.atTop (nhds 0) := by
      have ht1 : Filter.Tendsto (fun x : ℝ => x ^ (1 - a)) Filter.atTop (nhds 0) := by
        have := tendsto_rpow_neg_atTop (by linarith : 0 < a - 1)
        simpa [show -(a - 1) = 1 - a by ring] using this
      have ht2 : Filter.Tendsto (fun x : ℝ => x ^ (-a)) Filter.atTop (nhds 0) :=
        tendsto_rpow_neg_atTop (by linarith : 0 < a)
      simpa only [mul_zero, add_zero] using (ht1.const_mul (1 / a)).add (ht2.const_mul (1 / a ^ 2))
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by
      have := Real.log_nonneg hx; positivity), abs_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
    have hlog : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx_pos]
    have hmul : x * x ^ (-a) = x ^ (1 - a) := by
      conv_lhs => lhs; rw [← Real.rpow_one x]
      rw [← Real.rpow_add hx_pos, sub_eq_add_neg]
    have hdiv : Real.log x / a ≤ x / a := div_le_div_of_nonneg_right hlog (by linarith)
    calc (Real.log x / a + 1 / a ^ 2) * x ^ (-a)
        ≤ (x / a + 1 / a ^ 2) * x ^ (-a) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hx_pos.le _)
      _ = (1 / a) * (x * x ^ (-a)) + (1 / a ^ 2) * x ^ (-a) := by ring
      _ = (1 / a) * x ^ (1 - a) + (1 / a ^ 2) * x ^ (-a) := by rw [hmul]
  have hint : MeasureTheory.IntegrableOn (fun x : ℝ => Real.log x * x ^ (-a - 1))
      (Set.Ioi (1 : ℝ)) MeasureTheory.volume := by
    have hdom : MeasureTheory.IntegrableOn (fun x : ℝ => x ^ (-a))
        (Set.Ioi (1 : ℝ)) MeasureTheory.volume :=
      (integrableOn_Ioi_rpow_iff zero_lt_one).mpr (by linarith)
    refine hdom.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun x hx => ?_) measurableSet_Ioi
      have hx_pos : 0 < x := lt_trans zero_lt_one hx
      exact ((Real.continuousAt_log hx_pos.ne').mul
        (Real.continuousAt_rpow_const x (-a - 1) (Or.inl hx_pos.ne'))).continuousWithinAt
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
      have hx1 : 1 ≤ x := (Set.mem_Ioi.mp hx).le
      have hx_pos : 0 < x := lt_trans zero_lt_one hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.log_nonneg hx1),
        abs_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
      have hlog : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx_pos]
      have hmul : x * x ^ (-a - 1) = x ^ (-a) := by
        conv_lhs => lhs; rw [← Real.rpow_one x]
        rw [← Real.rpow_add hx_pos]; congr 1; ring
      calc Real.log x * x ^ (-a - 1) ≤ x * x ^ (-a - 1) :=
            mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hx_pos.le _)
        _ = x ^ (-a) := hmul
  have heval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hFd hint hF_tend
  rw [heval]
  dsimp only [F]
  simp only [Real.log_one, zero_div, zero_add, Real.one_rpow, mul_one, sub_neg_eq_add, zero_add]

lemma norm_deriv_LFunctionTrivChar₁_le {w : ℂ} (hw : 0 < w.re) :
    ‖deriv (DirichletCharacter.LFunctionTrivChar₁ 1) w‖ ≤
      ‖dQpoly w‖ + ‖dP6poly w‖ / (4800 * (w.re + 4)) +
        ‖P6poly w‖ / (4800 * (w.re + 4) ^ 2) := by
  rw [deriv_LFunctionTrivChar₁_eq_gEM1' hw]
  set a : ℝ := w.re + 4
  have ha2 : 2 < a := by dsimp only [a]; linarith
  have ha1 : 1 < a := by linarith
  have hI5_norm : ‖I5 w‖ ≤ 1 / (4800 * a) := by
    unfold I5
    have hdom_int : MeasureTheory.IntegrableOn (fun x : ℝ => (1 / 4800 : ℝ) * x ^ (-a - 1))
        (Set.Ioi (1 : ℝ)) MeasureTheory.volume :=
      ((integrableOn_Ioi_rpow_iff zero_lt_one).mpr (by linarith)).const_mul _
    have hpt : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))),
        ‖(P5 x : ℂ) * (x : ℂ) ^ (-w - 5)‖ ≤ (1 / 4800 : ℝ) * x ^ (-a - 1) := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
      have hx_pos : 0 < x := lt_trans zero_lt_one hx
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
      have hre : (-w - 5).re = -a - 1 := by simp [a]; ring
      rw [hre]
      exact mul_le_mul_of_nonneg_right (abs_P5_le x) (Real.rpow_nonneg hx_pos.le _)
    calc ‖∫ x in Set.Ioi (1 : ℝ), (P5 x : ℂ) * (x : ℂ) ^ (-w - 5)‖
        ≤ ∫ x in Set.Ioi (1 : ℝ), ‖(P5 x : ℂ) * (x : ℂ) ^ (-w - 5)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ x in Set.Ioi (1 : ℝ), (1 / 4800 : ℝ) * x ^ (-a - 1) :=
          MeasureTheory.integral_mono_ae (integrableOn_P5_cpow hw).norm hdom_int hpt
      _ = (1 / 4800 : ℝ) * ∫ x in Set.Ioi (1 : ℝ), x ^ (-a - 1) :=
          MeasureTheory.integral_const_mul _ _
      _ = (1 / 4800 : ℝ) * (1 / a) := by rw [integral_Ioi_rpow_one ha1]
      _ = 1 / (4800 * a) := by rw [div_mul_div_comm, one_mul]
  have hI5'_norm :
      ‖∫ x in Set.Ioi (1 : ℝ),
        (P5 x : ℂ) * ((x : ℂ) ^ (-w - 5) * (-(Real.log x : ℂ)))‖ ≤ 1 / (4800 * a ^ 2) := by
    have hlog_int : MeasureTheory.IntegrableOn (fun x : ℝ => Real.log x * x ^ (-a - 1))
        (Set.Ioi (1 : ℝ)) MeasureTheory.volume := by
      have hdom : MeasureTheory.IntegrableOn (fun x : ℝ => x ^ (-a))
          (Set.Ioi (1 : ℝ)) MeasureTheory.volume :=
        (integrableOn_Ioi_rpow_iff zero_lt_one).mpr (by linarith)
      refine hdom.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable (fun x hx => ?_) measurableSet_Ioi
        have hx_pos : 0 < x := lt_trans zero_lt_one hx
        exact ((Real.continuousAt_log hx_pos.ne').mul
          (Real.continuousAt_rpow_const x (-a - 1) (Or.inl hx_pos.ne'))).continuousWithinAt
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
        have hx1 : 1 ≤ x := (Set.mem_Ioi.mp hx).le
        have hx_pos : 0 < x := lt_trans zero_lt_one hx
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.log_nonneg hx1),
          abs_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
        have hlog : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx_pos]
        have hmul : x * x ^ (-a - 1) = x ^ (-a) := by
          conv_lhs => lhs; rw [← Real.rpow_one x]
          rw [← Real.rpow_add hx_pos]; congr 1; ring
        calc Real.log x * x ^ (-a - 1) ≤ x * x ^ (-a - 1) :=
              mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hx_pos.le _)
          _ = x ^ (-a) := hmul
    have hdom_int : MeasureTheory.IntegrableOn
        (fun x : ℝ => (1 / 4800 : ℝ) * (Real.log x * x ^ (-a - 1)))
        (Set.Ioi (1 : ℝ)) MeasureTheory.volume := hlog_int.const_mul _
    have hpt : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))),
        ‖(P5 x : ℂ) * ((x : ℂ) ^ (-w - 5) * (-(Real.log x : ℂ)))‖ ≤
          (1 / 4800 : ℝ) * (Real.log x * x ^ (-a - 1)) := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
      have hx1 : 1 ≤ x := (Set.mem_Ioi.mp hx).le
      have hx_pos : 0 < x := lt_trans zero_lt_one hx
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos,
        abs_of_nonneg (Real.log_nonneg hx1)]
      have hre : (-w - 5).re = -a - 1 := by simp [a]; ring
      rw [hre, mul_comm (x ^ (-a - 1)) (Real.log x)]
      exact mul_le_mul_of_nonneg_right (abs_P5_le x)
        (mul_nonneg (Real.log_nonneg hx1) (Real.rpow_nonneg hx_pos.le _))
    have hmeas : MeasureTheory.AEStronglyMeasurable
        (fun x : ℝ => (P5 x : ℂ) * ((x : ℂ) ^ (-w - 5) * (-(Real.log x : ℂ))))
        (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) := by
      have hP : Measurable (fun x : ℝ => (P5 x : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp measurable_P5
      have hrest : MeasureTheory.AEStronglyMeasurable
          (fun x : ℝ => (x : ℂ) ^ (-w - 5) * (-(Real.log x : ℂ)))
          (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) := by
        refine ContinuousOn.aestronglyMeasurable (fun x hx => ?_) measurableSet_Ioi
        have hx_pos : 0 < x := lt_trans zero_lt_one hx
        exact ((hasDerivAt_ofReal_cpow_const (-w - 5) hx_pos).continuousAt.fun_mul
          (Complex.continuous_ofReal.continuousAt.comp
            (Real.continuousAt_log hx_pos.ne')).neg).continuousWithinAt
      exact hP.aestronglyMeasurable.mul hrest
    have hf_int : MeasureTheory.IntegrableOn
        (fun x : ℝ => (P5 x : ℂ) * ((x : ℂ) ^ (-w - 5) * (-(Real.log x : ℂ))))
        (Set.Ioi (1 : ℝ)) MeasureTheory.volume := hdom_int.mono' hmeas hpt
    calc ‖∫ x in Set.Ioi (1 : ℝ),
            (P5 x : ℂ) * ((x : ℂ) ^ (-w - 5) * (-(Real.log x : ℂ)))‖
        ≤ ∫ x in Set.Ioi (1 : ℝ),
            ‖(P5 x : ℂ) * ((x : ℂ) ^ (-w - 5) * (-(Real.log x : ℂ)))‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ x in Set.Ioi (1 : ℝ), (1 / 4800 : ℝ) * (Real.log x * x ^ (-a - 1)) :=
          MeasureTheory.integral_mono_ae hf_int.norm hdom_int hpt
      _ = (1 / 4800 : ℝ) * ∫ x in Set.Ioi (1 : ℝ), Real.log x * x ^ (-a - 1) :=
          MeasureTheory.integral_const_mul _ _
      _ = (1 / 4800 : ℝ) * (1 / a ^ 2) := by rw [integral_Ioi_log_mul_rpow_one ha2]
      _ = 1 / (4800 * a ^ 2) := by rw [div_mul_div_comm, one_mul]
  have htri1 := norm_sub_le (dQpoly w)
    (dP6poly w * I5 w + P6poly w * ∫ x in Set.Ioi (1 : ℝ),
      (P5 x : ℂ) * ((x : ℂ) ^ (-w - 5) * (-(Real.log x : ℂ))))
  have htri2 := norm_add_le (dP6poly w * I5 w)
    (P6poly w * ∫ x in Set.Ioi (1 : ℝ),
      (P5 x : ℂ) * ((x : ℂ) ^ (-w - 5) * (-(Real.log x : ℂ))))
  rw [norm_mul, norm_mul] at htri2
  have hm1 : ‖dP6poly w‖ * ‖I5 w‖ ≤ ‖dP6poly w‖ / (4800 * a) := by
    rw [div_eq_mul_inv, ← one_div]
    exact mul_le_mul_of_nonneg_left hI5_norm (norm_nonneg _)
  have hm2 : ‖P6poly w‖ * ‖∫ x in Set.Ioi (1 : ℝ),
      (P5 x : ℂ) * ((x : ℂ) ^ (-w - 5) * (-(Real.log x : ℂ)))‖ ≤ ‖P6poly w‖ / (4800 * a ^ 2) := by
    rw [div_eq_mul_inv, ← one_div]
    exact mul_le_mul_of_nonneg_left hI5'_norm (norm_nonneg _)
  linarith

/-! ### 4. Polynomial norm bounds on the bottom side (`1/2 ≤ w.re ≤ 17/10`, `w.im = 1`) -/

lemma norm_le_of_normSq_le {z : ℂ} {B : ℝ} (hB : 0 ≤ B) (hsq : Complex.normSq z ≤ B ^ 2) :
    ‖z‖ ≤ B := by
  have h1 : ‖z‖ ^ 2 ≤ B ^ 2 := by rw [Complex.sq_norm]; exact hsq
  nlinarith only [norm_nonneg z, hB, h1]

lemma box_bottom_bound (w : ℂ) (h1 : 1 / 2 ≤ w.re) (h2 : w.re ≤ 17 / 10) (h3 : w.im = 1) :
    ‖deriv (DirichletCharacter.LFunctionTrivChar₁ 1) w‖ ≤ 1 := by
  have hw_pos : 0 < w.re := by linarith
  have hmain := norm_deriv_LFunctionTrivChar₁_le hw_pos
  set s : ℝ := w.re
  have hw_eq : w = ⟨s, 1⟩ := Complex.ext rfl h3
  have hs_lo : 0 ≤ s - 1 / 2 := by linarith
  have hs_hi : 0 ≤ 17 / 10 - s := by linarith
  have ha_pos : 0 < s + 4 := by linarith
  have hdQ_le : ‖dQpoly w‖ ≤ 70 / 100 := by
    apply norm_le_of_normSq_le (by norm_num)
    have hdiff : (70 / 100 : ℝ) ^ 2 - Complex.normSq (dQpoly w) =
        (31624375 / 483729408 : ℝ) * ((17 / 10 : ℝ) - s) ^ 6 +
        (1452625 / 4478976 : ℝ) * (s - (1 / 2 : ℝ)) * ((17 / 10 : ℝ) - s) ^ 5 +
        (102684475 / 161243136 : ℝ) * (s - (1 / 2 : ℝ)) ^ 2 * ((17 / 10 : ℝ) - s) ^ 4 +
        (37348315 / 60466176 : ℝ) * (s - (1 / 2 : ℝ)) ^ 3 * ((17 / 10 : ℝ) - s) ^ 3 +
        (15885529 / 53747712 : ℝ) * (s - (1 / 2 : ℝ)) ^ 4 * ((17 / 10 : ℝ) - s) ^ 2 +
        (11269901 / 201553920 : ℝ) * (s - (1 / 2 : ℝ)) ^ 5 * ((17 / 10 : ℝ) - s) +
        (1382287 / 12093235200 : ℝ) * (s - (1 / 2 : ℝ)) ^ 6 := by
      rw [hw_eq]; unfold dQpoly
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im,
        pow_succ, pow_zero, zero_mul, sub_zero, add_zero]
      ring
    have hnn : 0 ≤ (70 / 100 : ℝ) ^ 2 - Complex.normSq (dQpoly w) := by rw [hdiff]; positivity
    linarith
  have hdP6_le : ‖dP6poly w‖ ≤ 287 * (s + 4) := by
    apply norm_le_of_normSq_le (by positivity)
    have hdiff : (287 * (s + 4)) ^ 2 - Complex.normSq (dP6poly w) =
        (1001373623046875 / 3869835264 : ℝ) * ((17 / 10 : ℝ) - s) ^ 10 +
        (5222675529296875 / 1934917632 : ℝ) * (s - (1 / 2 : ℝ)) * ((17 / 10 : ℝ) - s) ^ 9 +
        (5421088779296875 / 429981696 : ℝ) * (s - (1 / 2 : ℝ)) ^ 2 * ((17 / 10 : ℝ) - s) ^ 8 +
        (5588479615234375 / 161243136 : ℝ) * (s - (1 / 2 : ℝ)) ^ 3 * ((17 / 10 : ℝ) - s) ^ 7 +
        (39917437239765625 / 644972544 : ℝ) * (s - (1 / 2 : ℝ)) ^ 4 * ((17 / 10 : ℝ) - s) ^ 6 +
        (8016368317690625 / 107495424 : ℝ) * (s - (1 / 2 : ℝ)) ^ 5 * ((17 / 10 : ℝ) - s) ^ 5 +
        (39176995457663125 / 644972544 : ℝ) * (s - (1 / 2 : ℝ)) ^ 6 * ((17 / 10 : ℝ) - s) ^ 4 +
        (5210007588679375 / 161243136 : ℝ) * (s - (1 / 2 : ℝ)) ^ 7 * ((17 / 10 : ℝ) - s) ^ 3 +
        (4389484686688375 / 429981696 : ℝ) * (s - (1 / 2 : ℝ)) ^ 8 * ((17 / 10 : ℝ) - s) ^ 2 +
        (2838291979303675 / 1934917632 : ℝ) * (s - (1 / 2 : ℝ)) ^ 9 * ((17 / 10 : ℝ) - s) +
        (11617032437471 / 3869835264 : ℝ) * (s - (1 / 2 : ℝ)) ^ 10 := by
      rw [hw_eq]; unfold dP6poly
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
        Complex.one_re, Complex.one_im, pow_succ, pow_zero, zero_mul, sub_zero, add_zero]
      ring
    have hnn : 0 ≤ (287 * (s + 4)) ^ 2 - Complex.normSq (dP6poly w) := by rw [hdiff]; positivity
    linarith
  have hP6_le : ‖P6poly w‖ ≤ 23 * (s + 4) ^ 2 := by
    apply norm_le_of_normSq_le (by positivity)
    have hdiff : (23 * (s + 4) ^ 2) ^ 2 - Complex.normSq (P6poly w) =
        (206556943115234375 / 8916100448256 : ℝ) * ((17 / 10 : ℝ) - s) ^ 12 +
        (223180536083984375 / 743008370688 : ℝ) * (s - (1 / 2 : ℝ)) * ((17 / 10 : ℝ) - s) ^ 11 +
        (2643509760361328125 / 1486016741376 : ℝ) * (s - (1 / 2 : ℝ)) ^ 2 * ((17 / 10 : ℝ) - s) ^ 10 +
        (14172689436400390625 / 2229025112064 : ℝ) * (s - (1 / 2 : ℝ)) ^ 3 * ((17 / 10 : ℝ) - s) ^ 9 +
        (15114353815600390625 / 990677827584 : ℝ) * (s - (1 / 2 : ℝ)) ^ 4 * ((17 / 10 : ℝ) - s) ^ 8 +
        (3199918096861328125 / 123834728448 : ℝ) * (s - (1 / 2 : ℝ)) ^ 5 * ((17 / 10 : ℝ) - s) ^ 7 +
        (23459373397726796875 / 743008370688 : ℝ) * (s - (1 / 2 : ℝ)) ^ 6 * ((17 / 10 : ℝ) - s) ^ 6 +
        (3452905339846778125 / 123834728448 : ℝ) * (s - (1 / 2 : ℝ)) ^ 7 * ((17 / 10 : ℝ) - s) ^ 5 +
        (17316262651109770625 / 990677827584 : ℝ) * (s - (1 / 2 : ℝ)) ^ 8 * ((17 / 10 : ℝ) - s) ^ 4 +
        (16556123395375420625 / 2229025112064 : ℝ) * (s - (1 / 2 : ℝ)) ^ 9 * ((17 / 10 : ℝ) - s) ^ 3 +
        (2873901217823192125 / 1486016741376 : ℝ) * (s - (1 / 2 : ℝ)) ^ 10 * ((17 / 10 : ℝ) - s) ^ 2 +
        (176245470790544615 / 743008370688 : ℝ) * (s - (1 / 2 : ℝ)) ^ 11 * ((17 / 10 : ℝ) - s) +
        (12590151145424999 / 8916100448256 : ℝ) * (s - (1 / 2 : ℝ)) ^ 12 := by
      rw [hw_eq]; unfold P6poly
      simp only [map_mul]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im,
        sub_zero, add_zero]
      ring
    have hnn : 0 ≤ (23 * (s + 4) ^ 2) ^ 2 - Complex.normSq (P6poly w) := by rw [hdiff]; positivity
    linarith
  have h1' : ‖dP6poly w‖ / (4800 * (s + 4)) ≤ 287 / 4800 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h2' : ‖P6poly w‖ / (4800 * (s + 4) ^ 2) ≤ 23 / 4800 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  linarith

end

end BoxEM5Engine

open Real Complex

theorem solution (w : ℂ) (h1 : 1 / 2 ≤ w.re) (h2 : w.re ≤ 17 / 10)
    (h3 : w.im = 1) :
    ‖deriv (DirichletCharacter.LFunctionTrivChar₁ 1) w‖ ≤ 1 :=
  BoxEM5Engine.box_bottom_bound w h1 h2 h3
