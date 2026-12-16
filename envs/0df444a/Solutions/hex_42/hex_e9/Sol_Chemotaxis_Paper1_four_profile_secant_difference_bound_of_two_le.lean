-- Prove2me | solution 1 for Chemotaxis.Paper1.four_profile_secant_difference_bound_of_two_le
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:01:50.804826+00:00
-- url     : https://prove2.me/submissions/d28199a4-5d83-4a5f-873b-abd7cc9ba044

import Definitions.hex_a5.hex_3a.Def_Chemotaxis_Paper1_Theorem12MeanCoefficients
import Definitions.hex_b1.hex_55.Def_Chemotaxis_Paper1_WaveRotheStep
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
noncomputable section
namespace Chemotaxis.Paper1
theorem meanCoefficient_mul_sub (beta s r : ℝ) :
    meanCoefficient beta s r * (s - r) = s ^ beta - r ^ beta := by
  by_cases hsr : s = r
  · simp [meanCoefficient, hsr]
  · rw [meanCoefficient, if_neg hsr, div_mul_cancel₀]
    exact sub_ne_zero.mpr hsr
/-- For powers at least one, the canonical coefficient agrees with the
literal segment integral in the paper. -/
theorem integralMeanCoefficient_eq
    {beta s r : ℝ} (hbeta : 1 ≤ beta) :
    integralMeanCoefficient beta s r =
      meanCoefficient beta s r := by
  let path : ℝ → ℝ := fun tau => r + tau * (s - r)
  let pathDeriv : ℝ → ℝ := fun tau =>
    (beta * path tau ^ (beta - 1)) * (s - r)
  have hpath : ∀ tau : ℝ, HasDerivAt path (s - r) tau := by
    intro tau
    dsimp [path]
    convert (hasDerivAt_const tau r).add
      ((hasDerivAt_id tau).mul_const (s - r)) using 1 <;> (try rfl)
    ring
  have hderiv : ∀ tau ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun z => path z ^ beta) (pathDeriv tau) tau := by
    intro tau _htau
    dsimp [pathDeriv]
    convert (hpath tau).rpow_const (Or.inr hbeta) using 1; ring
  have hpath_cont : Continuous path := by
    dsimp [path]
    fun_prop
  have hpow_cont : Continuous (fun tau => path tau ^ (beta - 1)) :=
    hpath_cont.rpow_const (fun _ => Or.inr (by linarith))
  have hint : IntervalIntegrable pathDeriv MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    dsimp [pathDeriv]
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hmul :
      integralMeanCoefficient beta s r * (s - r) =
        s ^ beta - r ^ beta := by
    rw [integralMeanCoefficient]
    rw [← intervalIntegral.integral_mul_const]
    convert hftc using 1
    · apply intervalIntegral.integral_congr
      intro tau _htau
      dsimp [pathDeriv, path]
      congr 2
      ring_nf
    · dsimp [path]
      ring_nf
  by_cases hsr : s = r
  · subst r
    rw [integralMeanCoefficient, meanCoefficient, if_pos rfl]
    have hfun :
        (fun tau : ℝ =>
          beta * (tau * s + (1 - tau) * s) ^ (beta - 1)) =
          fun _tau : ℝ => beta * s ^ (beta - 1) := by
      funext tau
      congr 2
      ring
    rw [hfun, intervalIntegral.integral_const]
    simp
  · apply mul_right_cancel₀ (sub_ne_zero.mpr hsr)
    rw [hmul, meanCoefficient_mul_sub]
theorem meanCoefficient_abs_le
    {beta M s r : ℝ} (hbeta : 1 ≤ beta) (hM : 0 ≤ M)
    (hs : s ∈ Set.Icc (0 : ℝ) M) (hr : r ∈ Set.Icc (0 : ℝ) M) :
    |meanCoefficient beta s r| ≤ beta * M ^ (beta - 1) := by
  have hLip := rpow_m_lipschitz_on_Icc hbeta hM
  have hL0 : 0 ≤ rpowLip beta M := rpowLip_nonneg hbeta hM
  have hdist := hLip hs hr
  rw [edist_dist, edist_dist] at hdist
  have hpow : |s ^ beta - r ^ beta| ≤ rpowLip beta M * |s - r| := by
    have hdist' : dist (s ^ beta) (r ^ beta) ≤
        (Real.toNNReal (rpowLip beta M) : ℝ) * dist s r := by
      rw [← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at hdist
      exact hdist
    rw [Real.coe_toNNReal _ hL0] at hdist'
    simpa [Real.dist_eq] using hdist'
  by_cases hsr : s = r
  · rw [meanCoefficient, if_pos hsr, abs_of_nonneg
        (mul_nonneg (le_trans zero_le_one hbeta)
          (Real.rpow_nonneg hs.1 _))]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hs.1 hs.2 (by linarith))
      (le_trans zero_le_one hbeta)
  · rw [meanCoefficient, if_neg hsr, abs_div]
    apply (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hsr))).2
    simpa [rpowLip] using hpow
end Chemotaxis.Paper1
end
end

open Chemotaxis
open Chemotaxis.Paper1

theorem solution
    {m M a2 b2 a1 b1 : ℝ}
    (hm2 : 2 ≤ m) (hM : 0 ≤ M)
    (ha2 : a2 ∈ Set.Icc (0 : ℝ) M)
    (hb2 : b2 ∈ Set.Icc (0 : ℝ) M)
    (ha1 : a1 ∈ Set.Icc (0 : ℝ) M)
    (hb1 : b1 ∈ Set.Icc (0 : ℝ) M) :
    |meanCoefficient m a2 a1 -
        meanCoefficient m b2 b1| ≤
      m * (m - 1) * M ^ (m - 2) *
        (|a1 - b1| + |a2 - b2|) := by
  let au : ℝ → ℝ := fun tau => tau * a2 + (1 - tau) * a1
  let bu : ℝ → ℝ := fun tau => tau * b2 + (1 - tau) * b1
  let C : ℝ := m * (m - 1) * M ^ (m - 2) *
    (|a1 - b1| + |a2 - b2|)
  have hm : 1 ≤ m := by linarith
  have hq : 1 ≤ m - 1 := by linarith
  have hm0 : 0 ≤ m := by linarith
  have hq0 : 0 ≤ m - 1 := by linarith
  have hMq0 : 0 ≤ M ^ (m - 2) := Real.rpow_nonneg hM _
  have hC0 : 0 ≤ C := by
    dsimp [C]
    positivity
  have hseg (tau : ℝ) (htau : tau ∈ Set.Icc (0 : ℝ) 1) :
      au tau ∈ Set.Icc (0 : ℝ) M ∧ bu tau ∈ Set.Icc (0 : ℝ) M := by
    have hau := (convex_Icc (0 : ℝ) M).add_smul_sub_mem ha1 ha2 htau
    have hbu := (convex_Icc (0 : ℝ) M).add_smul_sub_mem hb1 hb2 htau
    have haueq : au tau = a1 + tau * (a2 - a1) := by
      dsimp [au]
      ring
    have hbueq : bu tau = b1 + tau * (b2 - b1) := by
      dsimp [bu]
      ring
    constructor
    · rw [haueq]
      exact hau
    · rw [hbueq]
      exact hbu
  have hwu (tau : ℝ) (htau : tau ∈ Set.Icc (0 : ℝ) 1) :
      |au tau - bu tau| ≤ |a1 - b1| + |a2 - b2| := by
    have ht0 : 0 ≤ tau := htau.1
    have ht1 : tau ≤ 1 := htau.2
    have h1t0 : 0 ≤ 1 - tau := sub_nonneg.mpr ht1
    calc
      |au tau - bu tau| =
          |tau * (a2 - b2) + (1 - tau) * (a1 - b1)| := by
            congr 1
            dsimp [au, bu]
            ring
      _ ≤ |tau * (a2 - b2)| + |(1 - tau) * (a1 - b1)| :=
        abs_add_le _ _
      _ = tau * |a2 - b2| + (1 - tau) * |a1 - b1| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg h1t0]
      _ ≤ |a2 - b2| + |a1 - b1| := by
        exact add_le_add
          (mul_le_of_le_one_left (abs_nonneg _) ht1)
          (mul_le_of_le_one_left (abs_nonneg _) (by linarith))
      _ = |a1 - b1| + |a2 - b2| := add_comm _ _
  have hpoint (tau : ℝ) (htau : tau ∈ Set.Icc (0 : ℝ) 1) :
      |m * (au tau ^ (m - 1) - bu tau ^ (m - 1))| ≤ C := by
    rcases hseg tau htau with ⟨hau, hbu⟩
    have hA := meanCoefficient_abs_le
      (beta := m - 1) (M := M) (s := au tau) (r := bu tau)
      hq hM hau hbu
    have hA' :
        |meanCoefficient (m - 1) (au tau) (bu tau)| ≤
          (m - 1) * M ^ (m - 2) := by
      convert hA using 1; ring_nf
    have hpowid := meanCoefficient_mul_sub
      (m - 1) (au tau) (bu tau)
    have habspow :
        |au tau ^ (m - 1) - bu tau ^ (m - 1)| =
          |meanCoefficient (m - 1) (au tau) (bu tau)| *
            |au tau - bu tau| := by
      rw [← hpowid, abs_mul]
    rw [abs_mul, abs_of_nonneg hm0, habspow]
    dsimp [C]
    calc
      m * (|meanCoefficient (m - 1) (au tau) (bu tau)| *
          |au tau - bu tau|) ≤
          m * (((m - 1) * M ^ (m - 2)) * |au tau - bu tau|) := by
        gcongr
      _ ≤ m * (((m - 1) * M ^ (m - 2)) *
          (|a1 - b1| + |a2 - b2|)) := by
        gcongr
        exact hwu tau htau
      _ = m * (m - 1) * M ^ (m - 2) *
          (|a1 - b1| + |a2 - b2|) := by ring
  have hinta : IntervalIntegrable
      (fun tau : ℝ => m * au tau ^ (m - 1)) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    apply Continuous.const_mul
    apply Continuous.rpow_const
    · dsimp [au]
      fun_prop
    · intro _
      exact Or.inr hq0
  have hintb : IntervalIntegrable
      (fun tau : ℝ => m * bu tau ^ (m - 1)) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    apply Continuous.const_mul
    apply Continuous.rpow_const
    · dsimp [bu]
      fun_prop
    · intro _
      exact Or.inr hq0
  have hcoefint :
      meanCoefficient m a2 a1 - meanCoefficient m b2 b1 =
        ∫ tau : ℝ in 0..1,
          (m * (au tau ^ (m - 1) - bu tau ^ (m - 1))) := by
    rw [← integralMeanCoefficient_eq hm,
      ← integralMeanCoefficient_eq hm]
    unfold integralMeanCoefficient
    rw [← intervalIntegral.integral_sub hinta hintb]
    apply intervalIntegral.integral_congr
    intro tau _htau
    dsimp [au, bu]
    ring
  rw [hcoefint]
  simpa [Real.norm_eq_abs, abs_of_nonneg hC0] using
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (C := C)
      (f := fun tau : ℝ =>
        m * (au tau ^ (m - 1) - bu tau ^ (m - 1)))
      (fun tau htau => by
        rw [Real.norm_eq_abs]
        exact hpoint tau (by
          simpa [Set.uIcc_of_le zero_le_one] using
            (Set.uIoc_subset_uIcc htau))))
