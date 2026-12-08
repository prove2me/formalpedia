-- Prove2me | solution 1 for Noba2018.Periodic.fixedWindowDerivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:24:10.128043+00:00
-- url     : https://prove2.me/submissions/029863ef-2fa1-4c2f-a7cd-b37c0f8c3679

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- Differentiate a fixed positive interval in the outer variable. The
shifted scale argument is uniformly away from its potentially singular
origin as long as x>b. -/
theorem solution (V V' W : ℝ → ℝ) (b x : ℝ) (hb : 0 ≤ b) (hbx : b < x)
    (hV : Measurable V) (hV' : Measurable V') (hW : Measurable W)
    (hVc : ContinuousOn V (Ioi 0)) (hV'c : ContinuousOn V' (Ioi 0))
    (hD : ∀ s > 0, HasDerivAt V (V' s) s) (hWI : IntervalIntegrable W volume 0 b) :
    HasDerivAt (fun y => ∫ u in (0 : ℝ)..b, V (y-u)*W u)
      (∫ u in (0 : ℝ)..b, V' (x-u)*W u) x := by
  let a := (b+x)/2
  let U := Ioo a (x+1)
  let K := Icc ((x-b)/2) (x+1)
  let ν := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) b)
  have hU : U ∈ 𝓝 x := Ioo_mem_nhds (by dsimp [a]; linarith) (by linarith)
  have hKO : K ⊆ Ioi 0 := by
    intro z hz
    exact (by dsimp [K] at hz; linarith [hz.1] : 0 < z)
  have hK (y u : ℝ) (hy : y ∈ U) (hu : u ∈ Ioc (0 : ℝ) b) : y-u ∈ K := by
    rcases hy with ⟨hl,hr⟩
    change a < y at hl
    dsimp [a] at hl
    exact ⟨by linarith [hu.2],by linarith [hu.1]⟩
  have hxU : x ∈ U := mem_of_mem_nhds hU
  obtain ⟨B,hB⟩ := (show IsCompact K from isCompact_Icc).exists_bound_of_continuousOn (hV'c.mono hKO)
  obtain ⟨A,hA⟩ := (show IsCompact K from isCompact_Icc).exists_bound_of_continuousOn (hVc.mono hKO)
  have hν : ∀ᵐ u ∂ν, u ∈ Ioc (0 : ℝ) b := ae_restrict_mem measurableSet_Ioc
  let F y u := V (y-u)*W u
  let F' y u := V' (y-u)*W u
  have hMF (y : ℝ) : AEStronglyMeasurable (F y) ν := by unfold F; fun_prop
  have hMF' (y : ℝ) : AEStronglyMeasurable (F' y) ν := by unfold F'; fun_prop
  have hI : Integrable (F x) ν := by
    refine (hWI.1.norm.const_mul A).mono' (hMF x) ?_
    filter_upwards [hν] with u hu
    change ‖V (x-u)*W u‖ ≤ A*‖W u‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hA _ (hK x u hxU hu)) (norm_nonneg _)
  have hl := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := ν) (F := F) (F' := F') (bound := fun u => B*‖W u‖) hU
    (.of_forall hMF) hI (hMF' x) ?_ (hWI.1.norm.const_mul B) ?_
  · simpa only [F,F',ν,intervalIntegral.integral_of_le hb] using hl.2
  · filter_upwards [hν] with u hu
    intro y hy
    change ‖V' (y-u)*W u‖ ≤ B*‖W u‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB _ (hK y u hy hu)) (norm_nonneg _)
  · filter_upwards [hν] with u hu
    intro y hy
    have H := ((hD (y-u) (hKO (hK y u hy hu))).comp y ((hasDerivAt_id y).sub_const u)).mul_const (W u)
    simpa [F,F'] using H

#print axioms solution
