-- Prove2me | solution 1 for KLP2012.Bridges.zeroThresholdSlopeMixture
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:05:55.801681+00:00
-- url     : https://prove2.me/submissions/7921c040-0ff4-45bc-9fc8-070dc18f19ba

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_17.hex_8e.Thm_Noba2018_Periodic_laplaceMixtureDerivative
import Theorems.hex_49.hex_d9.Thm_Noba2018_Periodic_Bridges_scalePrimitiveDerivatives
open MeasureTheory Set Filter Noba2018.Periodic
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (V : ℝ → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hV0 : ∀ t<0,V t=0) (hVp : ∀ t≥0,0≤V t)
    (hVcont : ContinuousOn V (Ici 0)) (hVm : MonotoneOn V (Ici 0))
    (A r δ : ℝ) (hr : 0<r) (hδ : 0≤δ)
    (hE : ∀ x>0,V x=A*Real.exp (r*x)-(∫ t in Ioi (0:ℝ),Real.exp (-x*t) ∂μ)) :
    let u (x : ℝ) := (δ/r)*V x+(-δ)*Wbar V x
    AntitoneOn (deriv u) (Ioi 0) ∧
    ∀ x > 0, deriv u x=(δ/r)*deriv V x-δ*V x := by
  intro u
  obtain ⟨_,hPD,_⟩ := Noba2018.Periodic.Bridges.scalePrimitiveDerivatives V hV0 hVp hVcont hVm
  let M₀ (x : ℝ) := ∫ t in Ioi (0:ℝ),Real.exp (-x*t) ∂μ
  let M₁ (x : ℝ) := ∫ t in Ioi (0:ℝ),t*Real.exp (-x*t) ∂μ
  have hM (x : ℝ) (hx : 0<x) : HasDerivAt M₀ (-(M₁ x)) x := by
    simpa only [M₀,M₁,pow_zero,one_mul,pow_one,zero_add] using (laplaceMixtureDerivative μ 0 x hx).1
  have hVd (x : ℝ) (hx : 0<x) :
      HasDerivAt V (A*(r*Real.exp (r*x))+M₁ x) x := by
    have he : HasDerivAt (fun y=>Real.exp (r*y)) (r*Real.exp (r*x)) x := by
      simpa only [id_eq,mul_one,mul_comm (Real.exp (r*x)) r] using ((hasDerivAt_id x).const_mul r).exp
    have h := (he.const_mul A).sub (hM x hx)
    have h' := h.congr_of_eventuallyEq (show V =ᶠ[𝓝 x] fun y=>A*Real.exp (r*y)-M₀ y from by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact hE y hy)
    simpa only [sub_neg_eq_add] using h'
  have hu (x : ℝ) (hx : 0<x) : deriv u x=(δ/r)*deriv V x-δ*V x := by
    have h := ((hVd x hx).const_mul (δ/r)).add ((hPD x hx.ne').const_mul (-δ))
    have h' : HasDerivAt u ((δ/r)*(A*(r*Real.exp (r*x))+M₁ x)+(-δ)*V x) x := h
    rw [h'.deriv,(hVd x hx).deriv]
    ring
  have hu' (x : ℝ) (hx : 0<x) : deriv u x=(δ/r)*M₁ x+δ*M₀ x := by
    rw [hu x hx,(hVd x hx).deriv,hE x hx]
    change (δ/r)*(A*(r*Real.exp (r*x))+M₁ x)-δ*(A*Real.exp (r*x)-M₀ x)=_
    field_simp [hr.ne']
    ring
  have hMm (n : ℕ) (x y : ℝ) (hx : 0<x) (hy : 0<y) (hxy : x≤y) :
      (∫ t in Ioi (0:ℝ),t^n*Real.exp (-y*t) ∂μ) ≤
      ∫ t in Ioi (0:ℝ),t^n*Real.exp (-x*t) ∂μ := by
    apply integral_mono_ae (laplaceMixtureDerivative μ n y hy).2 (laplaceMixtureDerivative μ n x hx).2
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ:=μ)] with t ht
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (mem_Ioi.mp ht).le (sub_nonneg.mpr hxy)]))
      (pow_nonneg (mem_Ioi.mp ht).le _)
  refine ⟨?_,hu⟩
  intro x hx y hy hxy
  rw [hu' y hy,hu' x hx]
  have h0 : M₀ y≤M₀ x := by simpa only [M₀,pow_zero,one_mul] using hMm 0 x y hx hy hxy
  have h1 : M₁ y≤M₁ x := by simpa only [M₁,pow_one] using hMm 1 x y hx hy hxy
  exact add_le_add (mul_le_mul_of_nonneg_left h1 (div_nonneg hδ hr.le)) (mul_le_mul_of_nonneg_left h0 hδ)
