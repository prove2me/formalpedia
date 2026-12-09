-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.shiftedLogConvexAverage
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T23:54:03.339521+00:00
-- url     : https://prove2.me/submissions/a09fe1ec-8dd3-415f-84d0-9e877d3be691

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (ν : Measure ℝ)
    (hν : ∀ᵐ y ∂ν, 0 < y)
    (hf : ∀ x > 0, 0 < f x)
    (hlog : ConvexOn ℝ (Ioi 0) (fun x => Real.log (f x)))
    (hI : ∀ x ≥ 0, Integrable (fun y => f (x+y)) ν)
    (hpos : ∀ x ≥ 0, 0 < ∫ y, f (x+y) ∂ν) :
    ConvexOn ℝ (Ici 0) (fun x => Real.log (∫ y, f (x+y) ∂ν)) := by
  let A (x : ℝ) := ∫ y, f (x+y) ∂ν
  change ConvexOn ℝ (Ici 0) (fun x => Real.log (A x))
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx z hz a b ha hb hab
  have hx0 : 0 ≤ x := hx
  have hz0 : 0 ≤ z := hz
  have hax : 0 < A x := hpos x hx0
  have haz : 0 < A z := hpos z hz0
  let c := a*x+b*z
  let K := (A x)^a*(A z)^b
  have hc : 0 ≤ c := add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hz0)
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos hax _) (Real.rpow_pos_of_pos haz _)
  have point : ∀ᵐ y ∂ν, f (c+y) / K ≤ a*(f (x+y)/A x)+b*(f (z+y)/A z) := by
    filter_upwards [hν] with y hy
    have hxy : 0 < x+y := by linarith
    have hzy : 0 < z+y := by linarith
    have hcy : 0 < c+y := by linarith
    have hcc : a*(x+y)+b*(z+y) = c+y := by
      dsimp [c]
      calc _ = a*x+b*z+(a+b)*y := by ring
           _ = _ := by rw [hab, one_mul]
    have hh := hlog.2 (mem_Ioi.mpr hxy) (mem_Ioi.mpr hzy) ha hb hab
    simp only [smul_eq_mul] at hh
    rw [hcc] at hh
    have hm : f (c+y) ≤ f (x+y)^a*f (z+y)^b := by
      have hh' := (Real.log_le_iff_le_exp (hf _ hcy)).mp hh
      simpa only [Real.exp_add, mul_comm a, mul_comm b, Real.exp_mul,
        Real.exp_log (hf _ hxy), Real.exp_log (hf _ hzy)] using hh'
    calc
      _ ≤ f (x+y)^a*f (z+y)^b / K := div_le_div_of_nonneg_right hm hK.le
      _ = (f (x+y)/A x)^a * (f (z+y)/A z)^b := by
        dsimp [K]
        rw [Real.div_rpow (hf _ hxy).le hax.le, Real.div_rpow (hf _ hzy).le haz.le]
        ring
      _ ≤ _ := Real.geom_mean_le_arith_mean2_weighted ha hb
        (div_nonneg (hf _ hxy).le hax.le) (div_nonneg (hf _ hzy).le haz.le) hab
  have hi := integral_mono_ae ((hI c hc).div_const K)
    ((((hI x hx0).div_const (A x)).const_mul a).add
      (((hI z hz0).div_const (A z)).const_mul b)) point
  change (∫ y, f (c+y) / K ∂ν) ≤
    ∫ y, a*(f (x+y)/A x)+b*(f (z+y)/A z) ∂ν at hi
  rw [integral_div,
    integral_add (((hI x hx0).div_const (A x)).const_mul a)
      (((hI z hz0).div_const (A z)).const_mul b),
    integral_const_mul, integral_const_mul, integral_div, integral_div] at hi
  change A c / K ≤ a*(A x/A x)+b*(A z/A z) at hi
  rw [div_self hax.ne', div_self haz.ne', mul_one, mul_one, hab, div_le_iff₀ hK, one_mul] at hi
  have hres := (Real.log_le_log_iff (hpos c hc) hK).mpr hi
  change Real.log (A c) ≤ a*Real.log (A x)+b*Real.log (A z)
  rwa [show Real.log K = a*Real.log (A x)+b*Real.log (A z) from by
    dsimp [K]
    rw [Real.log_mul (Real.rpow_pos_of_pos hax _).ne' (Real.rpow_pos_of_pos haz _).ne',
      Real.log_rpow hax, Real.log_rpow haz]] at hres
