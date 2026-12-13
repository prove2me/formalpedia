-- Prove2me | solution 1 for KLP2012.Bridges.thresholdTailDerivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:19:21.438672+00:00
-- url     : https://prove2.me/submissions/7124284a-1fa1-4f15-98cb-fd42516f1e55

import Mathlib
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem solution (D : ℝ → ℝ) (r : ℝ)
    (hC : ContinuousOn D (Ioi 0))
    (hI : IntegrableOn (fun u=>Real.exp (-r*u)*D u) (Ioi 0)) :
    let H (b : ℝ) := r*Real.exp (r*b)*∫ y in Ioi b,Real.exp (-r*y)*D y
    ContinuousOn H (Ici 0) ∧ ∀ b>0, HasDerivAt H (r*(H b-D b)) b := by
  intro H
  let E (x : ℝ) := Real.exp (-r*x)*D x
  let F := (Ioi (0:ℝ)).indicator E
  let K (b : ℝ) := (∫ y in Ioi (0:ℝ),E y)-(∫ y in (0:ℝ)..b,F y)
  have iF : Integrable F := integrable_indicator_iff measurableSet_Ioi |>.2 hI
  have hKC : Continuous K := continuous_const.sub (intervalIntegral.continuous_primitive
    (fun a b=>iF.intervalIntegrable (a:=a) (b:=b)) 0)
  have hK (b : ℝ) (hb : 0≤b) : K b=∫ y in Ioi b,E y := by
    have hE := hI.mono_set (Ioi_subset_Ioi hb)
    have hS : (∫ y in Ioi (0:ℝ),E y)=(∫ y in Ioc (0:ℝ) b,E y)+(∫ y in Ioi b,E y) := by
      rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (hI.mono_set Ioc_subset_Ioi_self) hE,
        Ioc_union_Ioi_eq_Ioi hb]
    have hF' : (∫ y in Ioc (0:ℝ) b,F y)=(∫ y in Ioc (0:ℝ) b,E y) :=
      setIntegral_congr_fun measurableSet_Ioc fun y hy=>indicator_of_mem hy.1 _
    simp only [K,intervalIntegral.integral_of_le hb,hF',hS,add_sub_cancel_left]
  let G (b : ℝ) := r*Real.exp (r*b)*K b
  have hG (b : ℝ) (hb : 0≤b) : G b=H b := by dsimp only [G,H];rw [hK b hb]
  have eC : Continuous (fun b : ℝ=>r*Real.exp (r*b)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  refine ⟨(eC.mul hKC).continuousOn.congr (fun b hb=>(hG b hb).symm),?_⟩
  intro b hb
  have hEb : ContinuousAt E b :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hC).continuousAt
      (Ioi_mem_nhds hb)
  have hEq : F =ᶠ[𝓝 b] E := by
    filter_upwards [Ioi_mem_nhds hb] with y hy
    exact indicator_of_mem hy _
  have hFb : ContinuousAt F b := hEb.congr hEq.symm
  have hi := intervalIntegral.integral_hasDerivAt_right (iF.intervalIntegrable (a:=0) (b:=b))
    iF.aestronglyMeasurable.stronglyMeasurableAtFilter hFb
  have hKd : HasDerivAt K (-E b) b := by
    have hE' : F b=E b := indicator_of_mem hb _
    have h' := (hasDerivAt_const b (∫ y in Ioi (0:ℝ),E y)).sub hi
    rw [zero_sub,hE'] at h'
    exact h'

  have hEd : HasDerivAt (fun b : ℝ => r*Real.exp (r*b)) (r*(r*Real.exp (r*b))) b := by
    simpa only [id_eq,mul_one,mul_comm (Real.exp _ ) r] using ((((hasDerivAt_id b).const_mul r).exp).const_mul r)
  have HH := hEd.mul hKd
  have hMul : Real.exp (r*b)*Real.exp (-r*b)=1 := by
    rw [← Real.exp_add,show r*b + -r*b=0 by ring,Real.exp_zero]
  have hAlg : (r*(r*Real.exp (r*b)))*K b+(r*Real.exp (r*b))*(-E b)=r*(H b-D b) := by
    rw [← hG b hb.le]
    dsimp only [G,E]
    linear_combination -(r*D b)*hMul
  rw [hAlg] at HH
  refine HH.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hb] with y hy
  exact (hG y (mem_Ioi.mp hy).le).symm
