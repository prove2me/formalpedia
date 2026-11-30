-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.bivariateSubordinatorChronologicalNoFixedJumpV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:09:06.723456+00:00
-- url     : https://prove2.me/submissions/b539e6f5-a821-4832-89b5-3a9d6da7a8c4

import Mathlib
import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
import Theorems.hex_25.hex_06.Thm_Kyprianou_Ch04_ito43_levy_matching_limits
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- The chronological coordinate of a bivariate subordinator has no fixed-time jump. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : NNReal → Omega → NNReal × NNReal)
    (hS : IsBivariateSubordinator P S) (t : NNReal) (ht : 0 < t) :
    ∀ᵐ w ∂P, ContinuousWithinAt (fun r => (S r w).1) (Iio t) t := by
  classical
  let l := nhdsWithin t (Iio t)
  haveI : l.NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  let X (r : NNReal) (w : Omega) : Real := ((S r w).1:Real)
  let Y (w : Omega) : Real :=
    if h : ∃ y : NNReal × NNReal, Tendsto (fun r => S r w) l (nhds y)
    then (h.choose.1:Real) else 0
  have hLeft : ∀ᵐ w ∂P, Tendsto (fun r => X r w) l (nhds (Y w)) := by
    filter_upwards [hS.2.2.2.2.2] with w hw
    have h := (hw t).2.resolve_left ht.ne'
    dsimp only [Y]
    rw [dif_pos h]
    exact NNReal.continuous_coe.continuousAt.tendsto.comp
      (continuous_fst.continuousAt.tendsto.comp h.choose_spec)
  let U (r : NNReal) (w : Omega) := X t w-X (min r t) w
  let V (r : NNReal) (w : Omega) := X (t-min r t) w
  have hm (r : NNReal) : Measurable (X r) := (hS.1 r).fst.coe_nnreal_real
  have hUm (r : NNReal) : AEMeasurable (U r) P := ((hm t).sub (hm _)).aemeasurable
  have hVm (r : NNReal) : AEMeasurable (V r) P := (hm _).aemeasurable
  have hUL : ∀ᵐ w ∂P, Tendsto (fun r => U r w) l (nhds (X t w-Y w)) := by
    filter_upwards [hLeft] with w hw
    apply (tendsto_const_nhds.sub hw).congr'
    filter_upwards [self_mem_nhdsWithin (a:=t) (s:=Iio t)] with r hr
    simp [U,min_eq_left (mem_Iio.mp hr).le]
  have htime : Tendsto (fun r : NNReal => t-min r t) l (nhds 0) := by
    have h := ((continuous_const.sub (continuous_id.min continuous_const) :
      Continuous (fun r : NNReal => t-min r t)).tendsto t).mono_left
      (show l ≤ nhds t from nhdsWithin_le_nhds)
    change Tendsto (fun r : NNReal => t-min r t) l (nhds (t-min t t)) at h
    simpa only [min_self,tsub_self] using h
  have hVL : ∀ᵐ w ∂P, Tendsto (fun r => V r w) l (nhds (0:Real)) := by
    filter_upwards [hS.2.1,hS.2.2.2.2.2] with w hz hc
    have hrc : Tendsto (fun r => S r w) (nhds (0:NNReal)) (nhds (0,0)) := by
      simpa only [Ici_zero_eq_univ,nhdsWithin_univ,hz] using (hc 0).1.tendsto
    exact (NNReal.continuous_coe.continuousAt.tendsto.comp
      (continuous_fst.continuousAt.tendsto.comp hrc)).comp htime
  have hLaw (r : NNReal) : P.map (U r) = P.map (V r) := by
    let f : NNReal × NNReal → Real := fun z => (z.1:Real)
    have hf : Measurable f := measurable_fst.coe_nnreal_real
    have h := hS.2.2.2.1 (min r t) (t-min r t)
    rw [add_tsub_cancel_of_le (min_le_right r t)] at h
    have hh := congrArg (Measure.map f) h
    have hd : Measurable (fun w => S t w-S (min r t) w) := by
      change Measurable (fun w => ((S t w).1-(S (min r t) w).1,(S t w).2-(S (min r t) w).2))
      exact ((hS.1 t).fst.sub (hS.1 (min r t)).fst).prodMk
        ((hS.1 t).snd.sub (hS.1 (min r t)).snd)
    rw [Measure.map_map hf hd,Measure.map_map hf (hS.1 _)] at hh
    change Measure.map (U r) P = Measure.map (f ∘ S (t-min r t)) P
    rw [← hh]
    apply Measure.map_congr
    filter_upwards [hS.2.2.1] with w hw
    change ((S t w).1:Real)-((S (min r t) w).1:Real) = (((S t w).1-(S (min r t) w).1:NNReal):Real)
    exact (NNReal.coe_sub (hw.1 (min_le_right r t))).symm
  have hzero := Kyprianou.Ch04.ito43_levy_matching_limits P l U V
    (fun w => X t w-Y w) hUm hVm hUL hVL hLaw
  filter_upwards [hzero,hLeft] with w hz hw
  have he := sub_eq_zero.mp hz
  rw [← he] at hw
  change Tendsto (fun r => ((S r w).1:Real)) l (nhds ((S t w).1:Real)) at hw
  exact NNReal.tendsto_coe.mp hw
