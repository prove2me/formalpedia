-- Prove2me | solution 1 for Noba2021.Bridges.tripleAverageNormBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:22:55.638205+00:00
-- url     : https://prove2.me/submissions/4c3e4a48-c73b-4631-92d5-4e26df3e0c2e

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (hf : ∀ a b, IntervalIntegrable f volume a b)
    (ε : ℝ) (hε : 0 < ε) (x : ℝ) :
    let A (g : ℝ → ℝ) (y : ℝ) := (∫ s in ε..2*ε, g (y+s))/ε
    |A (A (A f)) x-f x|≤(∫ y in Icc (x-7*ε) (x+7*ε), |f y-f x|)/ε := by
  dsimp only
  let A (g : ℝ → ℝ) (y : ℝ) := (∫ s in ε..2*ε, g (y+s))/ε
  let B := Icc (x-7*ε) (x+7*ε)
  let C := (∫ y in B, |f y-f x|)/ε
  have he : ε≤2*ε := by linarith
  have hB : IntegrableOn (fun y => |f y-f x|) B volume :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : x-7*ε≤x+7*ε)).mp
      ((hf (x-7*ε) (x+7*ε)).sub intervalIntegrable_const)).abs
  have ha (g : ℝ → ℝ) (hg : ∀ a b, IntervalIntegrable g volume a b) :
      Continuous (A g) := by
    let F (z : ℝ) := ∫ u in (0:ℝ)..z, g u
    have H := intervalIntegral.continuous_primitive hg 0
    have hF : A g = fun z => (F (z+2*ε)-F (z+ε))/ε := by
      funext y
      unfold A F
      rw [intervalIntegral.integral_comp_add_left]
      congr 1
      linarith only [intervalIntegral.integral_add_adjacent_intervals (hg 0 (y+ε)) (hg (y+ε) (y+2*ε))]
    rw [hF]
    exact ((H.comp (continuous_id.add continuous_const)).sub (H.comp (continuous_id.add continuous_const))).div_const _
  have hV := ha f hf
  have hU := ha (A f) (fun a b => hV.intervalIntegrable a b)
  have hc : 0≤C := div_nonneg (integral_nonneg (fun _ => abs_nonneg _)) hε.le
  have hOne (y : ℝ) (hy : y∈Icc x (x+4*ε)) : |A f y-f x|≤C := by
    have hEq : A f y-f x=(∫ z in y+ε..y+2*ε, (f z-f x))/ε := by
      unfold A
      rw [intervalIntegral.integral_comp_add_left,intervalIntegral.integral_sub
        (hf (y+ε) (y+2*ε)) intervalIntegrable_const,sub_div,intervalIntegral.integral_const,smul_eq_mul]
      have h : (y+2*ε-(y+ε))*f x/ε=f x := by field_simp [hε.ne']; ring
      rw [h]
    rw [hEq,abs_div,abs_of_pos hε]
    apply div_le_div_of_nonneg_right _ hε.le
    have hO : y+ε≤y+2*ε := by linarith
    rw [intervalIntegral.integral_of_le hO,← Real.norm_eq_abs]
    have hsub : Ioc (y+ε) (y+2*ε) ⊆ B := fun z hz =>
      ⟨by linarith [hz.1,hy.1],by linarith [hz.2,hy.2]⟩
    exact (norm_integral_le_integral_norm _).trans (by
      simp only [Real.norm_eq_abs]
      exact setIntegral_mono_set hB (Eventually.of_forall (fun _ => abs_nonneg _))
        (Eventually.of_forall hsub))
  have hStep (g : ℝ → ℝ) (hg : Continuous g) (y : ℝ)
      (H : ∀ s∈Icc ε (2*ε), |g (y+s)-f x|≤C) : |A g y-f x|≤C := by
    have hI : IntervalIntegrable (fun s => g (y+s)) volume ε (2*ε) :=
      (hg.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
    have hEq : A g y-f x=(∫ s in ε..2*ε, (g (y+s)-f x))/ε := by
      unfold A
      rw [intervalIntegral.integral_sub hI intervalIntegrable_const,sub_div,
        intervalIntegral.integral_const,smul_eq_mul]
      have h : (2*ε-ε)*f x/ε=f x := by field_simp [hε.ne']; ring
      rw [h]
    have hN := intervalIntegral.norm_integral_le_of_norm_le_const
      (C:=C) (a:=ε) (b:=2*ε) (f:=fun s => g (y+s)-f x) (fun s hs => by
        rw [uIoc_of_le he] at hs
        simpa only [Real.norm_eq_abs] using H s ⟨hs.1.le,hs.2⟩)
    rw [hEq,abs_div,abs_of_pos hε]
    apply (div_le_iff₀ hε).2
    simpa only [Real.norm_eq_abs,show 2*ε-ε=ε by ring,abs_of_pos hε] using hN
  apply hStep (A (A f)) hU x
  intro s hs
  apply hStep (A f) hV (x+s)
  intro z hz
  exact hOne (x+s+z) ⟨by linarith [hs.1,hz.1],by linarith [hs.2,hz.2]⟩
