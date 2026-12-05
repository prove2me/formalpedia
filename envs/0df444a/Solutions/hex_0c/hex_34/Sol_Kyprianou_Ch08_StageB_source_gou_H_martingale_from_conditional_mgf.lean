-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_gou_H_martingale_from_conditional_mgf
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:06:05.40665+00:00
-- url     : https://prove2.me/submissions/ef6553a7-69b8-43d2-adde-f8b85106297b

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Martingale.Basic
import Theorems.hex_c4.hex_50.Thm_Kyprianou_Ch08_StageB_ou_H_martingale_from_initial_mgf
import Theorems.hex_8e.hex_72.Thm_Kyprianou_Ch08_StageB_source_gou_log_jumps_give_local_psi_quotient

open MeasureTheory Set Filter Topology Kyprianou.Ch08
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (M : GOUInput Ω P) (ψ : ℝ → ℝ) (y ν : ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P M.driver) ψ)
    (hLog : GOUHasLogJumpIntegrability M.driver.triplet.levyMeasure)
    (hIy : HIsIntegrable ψ M.meanReversion ν y)
    (h0 : ∀ᵐ w ∂P, GOUPath M y 0 w = y)
    (hMGFI : ∀ (t : ℝ≥0) (v : ℝ), 0 < v →
      Integrable (fun w => Real.exp (v*GOUPath M y t w)) P)
    (hCond : ∀ (s t : ℝ≥0), s ≤ t →
      ∀ (B : Set Ω), @MeasurableSet Ω (M.filtration s) B →
      ∀ v : ℝ, 0 < v →
        let r := M.meanReversion
        let c := Real.exp (-r*((t:ℝ)-(s:ℝ)))
        let A := fun z : ℝ => (1/r) * (∫ u in (0 : ℝ)..z, ψ u/u)
        (∫ w in B, Real.exp (v*GOUPath M y t w) ∂P) =
          Real.exp (A v-A (c*v)) *
            ∫ w in B, Real.exp ((c*v)*GOUPath M y s w) ∂P) :
    Martingale (fun (t : ℝ≥0) w =>
      Real.exp (-(M.meanReversion*ν)*(t:ℝ))*Htransform ψ M.meanReversion ν (GOUPath M y t w))
      M.filtration P := by
  let r := M.meanReversion
  let A₀ := fun z : ℝ => ∫ u in (0 : ℝ)..z, ψ u/u
  let A := fun z : ℝ => (1/r)*A₀ (max z 0)
  have hLoc := Kyprianou.Ch08.StageB.source_gou_log_jumps_give_local_psi_quotient
    Ω P M.driver ψ hψ hLog
  have hAc : ContinuousOn A₀ (Ici 0) := by
    intro u hu
    have hu₀ : 0 ≤ u := hu
    have hs : 0 < u+1 := by linarith
    have hC : ContinuousOn A₀ (Icc 0 (u+1)) := by
      simpa only [uIcc_of_le hs.le] using intervalIntegral.continuousOn_primitive_interval'
        (hLoc (u+1) hs) (a := (0 : ℝ)) left_mem_uIcc
    apply (hC u ⟨hu₀, by linarith⟩).mono_of_mem_nhdsWithin
    refine Filter.mem_of_superset (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by linarith : u < u+1)))) ?_
    intro b hb
    exact ⟨hb.1,hb.2⟩
  have hAM : Continuous (fun z : ℝ => A₀ (max z 0)) :=
    hAc.comp_continuous (continuous_id.max continuous_const) (fun z => le_max_right z 0)
  have hmA : Measurable A := (continuous_const.mul hAM).measurable
  have hY (t : ℝ≥0) : @Measurable Ω ℝ (M.filtration t) inferInstance (GOUPath M y t) :=
    measurable_const.mul (measurable_const.add (M.integralAdapted t))
  have hAgree (x : ℝ) :
      EqOn (fun v : ℝ => Real.exp (x*v-(1/r)*A₀ v)*v^(ν-1))
        (fun v => Real.exp (v*x-A v)*v^(ν-1)) (Ioi 0) := by
    intro v hv
    have hv' : 0 < v := hv
    simp only [A,max_eq_left hv'.le,mul_comm v x]
  have hI : IntegrableOn (fun v : ℝ => Real.exp (v*y-A v)*v^(ν-1)) (Ioi 0) :=
    hIy.2.2.congr_fun (hAgree y) measurableSet_Ioi
  have hTL := Kyprianou.Ch08.StageB.ou_H_martingale_from_initial_mgf
    P M.filtration (GOUPath M y) y hY h0 A hmA r ν hI hMGFI (by
      intro s t hst B hB v hv
      dsimp only [A]
      rw [max_eq_left hv.le, max_eq_left (mul_nonneg (Real.exp_nonneg _) hv.le)]
      exact hCond s t hst B hB v hv)
  have hH (x : ℝ) : Htransform ψ r ν x =
      ∫ v in Ioi (0 : ℝ), Real.exp (v*x-A v)*v^(ν-1) :=
    setIntegral_congr_fun measurableSet_Ioi (hAgree x)
  have he : (fun (t : ℝ≥0) w =>
      Real.exp (-(M.meanReversion*ν)*(t:ℝ))*Htransform ψ M.meanReversion ν (GOUPath M y t w)) =
    (fun (t : ℝ≥0) w => Real.exp (-(r*ν)*(t:ℝ)) *
      ∫ v in Ioi (0 : ℝ), Real.exp (v*GOUPath M y t w-A v)*v^(ν-1)) := by
    funext t w
    exact congrArg (fun z => Real.exp (-(r*ν)*(t:ℝ))*z) (hH (GOUPath M y t w))
  rw [he]
  exact hTL
