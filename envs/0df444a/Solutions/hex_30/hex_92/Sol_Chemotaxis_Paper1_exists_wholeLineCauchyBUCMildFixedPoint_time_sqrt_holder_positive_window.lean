-- Prove2me | solution 1 for Chemotaxis.Paper1.exists_wholeLineCauchyBUCMildFixedPoint_time_sqrt_holder_positive_window
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:23:46.207729+00:00
-- url     : https://prove2.me/submissions/b0bfe1fd-bbfe-4915-a673-238fe3215cef

import Definitions.hex_fa.hex_3d.Def_Chemotaxis_Paper1_WholeLineCauchyCanonicalSegments
import Definitions.hex_b1.hex_8a.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityBUCTimeHolder
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
 theorem one_sub_exp_neg_le_self
    (t : ℝ) :
    1 - Real.exp (-t) ≤ t := by
  have h := Real.add_one_le_exp (-t)
  linarith
 theorem le_sqrt_of_mem_Icc_zero_one
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t ≤ Real.sqrt t := by
  have hsqrt0 : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  have hsqrt1 : Real.sqrt t ≤ 1 := by
    simpa using Real.sqrt_le_sqrt ht.2
  nlinarith [Real.sq_sqrt ht.1]
/-- A bounded Lipschitz datum moves by an explicit `O(h) + O(sqrt h)`
amount under the modified whole-line heat flow. -/
theorem wholeLineCauchyHeatBUCTotal_dist_self_le_of_lipschitz
    {t M L : ℝ} (ht : 0 ≤ t) (hL : 0 ≤ L)
    (f : WholeLineBUC) (hfnorm : ‖f‖ ≤ M)
    (hlip : ∀ x y : ℝ, |f.1 y - f.1 x| ≤ L * |y - x|) :
    dist (wholeLineCauchyHeatBUCTotal t f) f ≤
      M * t + 2 * L * Real.sqrt t := by
  by_cases ht0 : t = 0
  · subst t
    simp
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  let H : WholeLineBUC := wholeLineHeatBUC t htpos f
  have hordinary : dist H f ≤
      L * (4 * t / Real.sqrt (4 * Real.pi * t)) := by
    simpa [H] using
      (wholeLineHeatBUC_dist_le_of_linear_modulus
        (t := t) (A := 0) (C := L) htpos f (by
          intro x y
          simpa using hlip x y))
  have hordinary' : dist H f ≤ 2 * L * Real.sqrt t := by
    calc
      dist H f ≤ L * (4 * t / Real.sqrt (4 * Real.pi * t)) := hordinary
      _ ≤ L * (2 * Real.sqrt t) :=
        mul_le_mul_of_nonneg_left
          (heatKernel_first_abs_moment_le_two_sqrt htpos) hL
      _ = 2 * L * Real.sqrt t := by ring
  have hexp0 : 0 ≤ Real.exp (-t) := Real.exp_nonneg _
  have hexp1 : Real.exp (-t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have habsexp : |Real.exp (-t) - 1| ≤ t := by
    rw [abs_of_nonpos (by linarith)]
    simpa [sub_eq_add_neg] using one_sub_exp_neg_le_self t
  have htotal : wholeLineCauchyHeatBUCTotal t f =
      Real.exp (-t) • H := by
    simp [wholeLineCauchyHeatBUCTotal, htpos, H,
      wholeLineCauchyHeatBUC_eq_smul]
  rw [htotal]
  have hdist_smul :
      dist (Real.exp (-t) • H) (Real.exp (-t) • f) =
        |Real.exp (-t)| * dist H f := by
    rw [WholeLineBUC.dist_eq_norm_sub]
    have heq : Real.exp (-t) • H - Real.exp (-t) • f =
        Real.exp (-t) • (H - f) := by module
    rw [heq, norm_smul, Real.norm_eq_abs,
      ← WholeLineBUC.dist_eq_norm_sub]
  have hdist_self : dist (Real.exp (-t) • f) f =
      |Real.exp (-t) - 1| * ‖f‖ := by
    rw [WholeLineBUC.dist_eq_norm_sub]
    have heq : Real.exp (-t) • f - f =
        (Real.exp (-t) - 1) • f := by module
    rw [heq, norm_smul, Real.norm_eq_abs]
  calc
    dist (Real.exp (-t) • H) f ≤
        dist (Real.exp (-t) • H) (Real.exp (-t) • f) +
          dist (Real.exp (-t) • f) f := dist_triangle _ _ _
    _ = Real.exp (-t) * dist H f +
        |Real.exp (-t) - 1| * ‖f‖ := by
      rw [hdist_smul, hdist_self, abs_of_nonneg hexp0]
    _ ≤ 1 * (2 * L * Real.sqrt t) + t * M := by
      exact add_le_add
        (mul_le_mul hexp1 hordinary' (dist_nonneg) (by norm_num))
        (mul_le_mul habsexp hfnorm (norm_nonneg _) ht)
    _ = M * t + 2 * L * Real.sqrt t := by ring
/-- The canonical displacement on a restart interval of length at most one
is bounded by an explicit multiple of the square root of its length. -/
theorem wholeLineCauchyBUCMildDisplacement_le_sqrt
    (p : CMParams) {M h : ℝ} (hM : 0 ≤ M)
    (hh : h ∈ Set.Icc (0 : ℝ) 1) :
    wholeLineCauchyBUCMildDisplacement p M h ≤
      (2 * |p.χ| *
          ((2 / Real.sqrt (4 * Real.pi)) * (M ^ p.m * M ^ p.γ)) +
        (M + M * (1 + M ^ p.α))) * Real.sqrt h := by
  have hsqrt : h ≤ Real.sqrt h := le_sqrt_of_mem_Icc_zero_one hh
  have hA : 0 ≤
      (2 / Real.sqrt (4 * Real.pi)) * (M ^ p.m * M ^ p.γ) := by
    positivity
  have hR : 0 ≤ M + M * (1 + M ^ p.α) := by positivity
  unfold wholeLineCauchyBUCMildDisplacement
  calc
    |p.χ| *
          (((2 / Real.sqrt (4 * Real.pi)) * (M ^ p.m * M ^ p.γ)) *
            (2 * Real.sqrt h)) +
        (M + M * (1 + M ^ p.α)) * h
        ≤ |p.χ| *
          (((2 / Real.sqrt (4 * Real.pi)) * (M ^ p.m * M ^ p.γ)) *
            (2 * Real.sqrt h)) +
          (M + M * (1 + M ^ p.α)) * Real.sqrt h := by
            gcongr
    _ = (2 * |p.χ| *
          ((2 / Real.sqrt (4 * Real.pi)) * (M ^ p.m * M ^ p.γ)) +
        (M + M * (1 + M ^ p.α))) * Real.sqrt h := by ring
theorem wholeLineCauchyBUCTimeSqrtConst_nonneg
    (p : CMParams) {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) :
    0 ≤ wholeLineCauchyBUCTimeSqrtConst p M B := by
  unfold wholeLineCauchyBUCTimeSqrtConst
  positivity
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
open Chemotaxis

theorem solution
    (p : CMParams) {M T a b theta eta : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (ha : 0 < a) (hab : a ≤ b) (hbT : b ≤ T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (heta0 : 0 < eta) (heta1 : eta < 1)
    (hrel : eta * (1 + theta) < theta)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M) :
    ∃ H : ℝ, 0 ≤ H ∧
      ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
        |t - s| ≤ 1 →
        dist
          (wholeLineBUCTrajectoryExtend hT
            (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) t)
          (wholeLineBUCTrajectoryExtend hT
            (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s) ≤
          H * |t - s| ^ (1 / 2 : ℝ) := by
  let U : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  have hstripWindow : ∀ q ∈ Set.Icc a b, ∀ x,
      (wholeLineBUCTrajectoryExtend hT U q).1 x ∈ Set.Icc (0 : ℝ) M := by
    intro q hq x
    have hq0 : 0 ≤ q := ha.le.trans hq.1
    have hqT : q ≤ T := hq.2.trans hbT
    let zq : Set.Icc (0 : ℝ) T := ⟨q, hq0, hqT⟩
    have hext : wholeLineBUCTrajectoryExtend hT U q = U zq :=
      wholeLineBUCTrajectoryExtend_eq hT U zq.2
    rw [hext]
    exact hstrip zq x
  rcases
      wholeLineCauchyBUCMildFixedPoint_spatial_deriv_bounded_positive_window
        p hM hT ha hab hbT u₀ hsmall htheta0 htheta1
          heta0 heta1 hrel hstripWindow with
    ⟨B, hB, hderiv⟩
  let H : ℝ := wholeLineCauchyBUCTimeSqrtConst p M B
  have hH : 0 ≤ H :=
    wholeLineCauchyBUCTimeSqrtConst_nonneg p hM hB
  refine ⟨H, hH, ?_⟩
  have hforward : ∀ {s t : ℝ}, s ∈ Set.Icc a b → t ∈ Set.Icc a b →
      s ≤ t → t - s ≤ 1 →
      dist (wholeLineBUCTrajectoryExtend hT U t)
          (wholeLineBUCTrajectoryExtend hT U s) ≤
        H * Real.sqrt (t - s) := by
    intro s t hs ht hst hdt
    let h : ℝ := t - s
    have hh0 : 0 ≤ h := by dsimp [h]; linarith
    have hh1 : h ≤ 1 := by simpa [h] using hdt
    by_cases hhzero : h = 0
    · have hts : t = s := by dsimp [h] at hhzero; linarith
      subst t
      simp
    have hh : 0 < h := lt_of_le_of_ne hh0 (Ne.symm hhzero)
    have hs0 : 0 < s := ha.trans_le hs.1
    have htT : t ≤ T := ht.2.trans hbT
    have hshT : s + h ≤ T := by dsimp [h]; linarith
    have hhT : h ≤ T := by
      dsimp [h]
      have hs_nonneg : 0 ≤ s := hs0.le
      linarith
    have hsmallh : wholeLineCauchyBUCMildRate p M h < 1 :=
      (wholeLineCauchyBUCMildRate_mono p hM hh0 hhT).trans_lt hsmall
    let zs : Set.Icc (0 : ℝ) T :=
      ⟨s, hs0.le, (le_add_of_nonneg_right hh0).trans hshT⟩
    let zt : Set.Icc (0 : ℝ) T := ⟨t, (ha.trans_le ht.1).le, htT⟩
    let V : WholeLineBUCTrajectory h :=
      wholeLineCauchyBUCMildFixedPoint p hM hh0 (U zs) hsmallh
    let zh : Set.Icc (0 : ℝ) h := ⟨h, hh0, le_rfl⟩
    have hshift := wholeLineCauchyBUCMildFixedPoint_shift_eq
      p hM hT u₀ hsmall hs0 hh hshT hsmallh hstrip
    have hshiftAt := congrArg (fun W : WholeLineBUCTrajectory h => W zh) hshift
    have hVt : V zh = U zt := by
      simpa [V, U, zs, zt, zh, h] using hshiftAt.symm
    have hnorm : ‖U zs‖ ≤ M := by
      change ‖(U zs).1‖ ≤ M
      refine (BoundedContinuousFunction.norm_le hM).2 ?_
      intro x
      rw [Real.norm_eq_abs, abs_of_nonneg (hstrip zs x).1]
      exact (hstrip zs x).2
    have hdiff : ∀ x, DifferentiableAt ℝ (U zs).1 x := by
      intro x
      simpa [U] using
        (wholeLineCauchyBUCMildFixedPoint_spatial_hasDerivAt_positive
          p hM hT u₀ hsmall zs hs0 x).differentiableAt
    have hderivB : ∀ x, |deriv (U zs).1 x| ≤ B := by
      intro x
      have hext : wholeLineBUCTrajectoryExtend hT U s = U zs :=
        wholeLineBUCTrajectoryExtend_eq hT U zs.2
      have hbx := hderiv s hs x
      rw [hext] at hbx
      exact hbx
    have hlip : ∀ x y : ℝ, |(U zs).1 y - (U zs).1 x| ≤
        B * |y - x| := by
      intro x y
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
        (s := Set.univ) (f := (U zs).1) (C := B)
        (fun w _ => hdiff w)
        (fun w _ => by rw [Real.norm_eq_abs]; exact hderivB w)
        convex_univ (Set.mem_univ x) (Set.mem_univ y)
      simpa [Real.norm_eq_abs] using hmv
    have hheat :=
      wholeLineCauchyHeatBUCTotal_dist_self_le_of_lipschitz
        hh0 hB (U zs) hnorm hlip
    have hhom := wholeLineCauchyBUCMildFixedPoint_dist_homogeneous_le
      p hM hh0 (U zs) hsmallh zh
    have hdisp := wholeLineCauchyBUCMildDisplacement_le_sqrt
      p hM (show h ∈ Set.Icc (0 : ℝ) 1 from ⟨hh0, hh1⟩)
    have hhsqrt : h ≤ Real.sqrt h :=
      le_sqrt_of_mem_Icc_zero_one ⟨hh0, hh1⟩
    have hheat' : dist (wholeLineCauchyHeatBUCTotal h (U zs)) (U zs) ≤
        (M + 2 * B) * Real.sqrt h := by
      calc
        dist (wholeLineCauchyHeatBUCTotal h (U zs)) (U zs) ≤
            M * h + 2 * B * Real.sqrt h := hheat
        _ ≤ M * Real.sqrt h + 2 * B * Real.sqrt h := by
          gcongr
        _ = (M + 2 * B) * Real.sqrt h := by ring
    rw [hVt] at hhom
    calc
      dist (wholeLineBUCTrajectoryExtend hT U t)
          (wholeLineBUCTrajectoryExtend hT U s) = dist (U zt) (U zs) := by
            rw [wholeLineBUCTrajectoryExtend_eq hT U zt.2,
              wholeLineBUCTrajectoryExtend_eq hT U zs.2]
      _ ≤ dist (U zt) (wholeLineCauchyHeatBUCTotal h (U zs)) +
          dist (wholeLineCauchyHeatBUCTotal h (U zs)) (U zs) :=
            dist_triangle _ _ _
      _ ≤ wholeLineCauchyBUCMildDisplacement p M h +
          (M + 2 * B) * Real.sqrt h := add_le_add hhom hheat'
      _ ≤
          (2 * |p.χ| *
                ((2 / Real.sqrt (4 * Real.pi)) * (M ^ p.m * M ^ p.γ)) +
              (M + M * (1 + M ^ p.α))) * Real.sqrt h +
            (M + 2 * B) * Real.sqrt h := add_le_add hdisp le_rfl
      _ = H * Real.sqrt (t - s) := by
        dsimp [H, wholeLineCauchyBUCTimeSqrtConst, h]
        ring
  intro s hs t ht hdist
  by_cases hst : s ≤ t
  · have hdt : t - s ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hst)] at hdist
      exact hdist
    have hbound := hforward hs ht hst hdt
    simpa [abs_of_nonneg (sub_nonneg.mpr hst), Real.sqrt_eq_rpow, U] using hbound
  · have hts : t ≤ s := le_of_not_ge hst
    have hdt : s - t ≤ 1 := by
      rw [abs_of_nonpos (sub_nonpos.mpr hts)] at hdist
      linarith
    have hbound := hforward ht hs hts hdt
    rw [dist_comm] at hbound
    have habs : |t - s| = s - t := by
      rw [abs_of_nonpos (sub_nonpos.mpr hts)]
      ring
    simpa [habs, Real.sqrt_eq_rpow, U] using hbound
