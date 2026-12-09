-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.initialShiftStieltjes
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:53:05.201076+00:00
-- url     : https://prove2.me/submissions/0685dbb5-9f83-4c18-874a-43e20442cc42

import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Tactic

open MeasureTheory Set Filter Function
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Increasing real paths starting at zero and differing by a constant at
strictly positive times have Stieltjes measures differing by an atom at zero. -/
theorem solution (F G : ℝ → ℝ) (hF : Monotone F) (hG : Monotone G)
    (c : ℝ) (hc : 0 ≤ c) (h0 : ∀ t ≤ 0, F t = 0 ∧ G t = 0)
    (hShift : ∀ t > 0, F t = c+G t) :
    hF.stieltjesFunction.measure = hG.stieltjesFunction.measure +
      ENNReal.ofReal c • Measure.dirac (0 : ℝ) := by
  have hNeg (a : ℝ) (ha : a < 0) :
      hF.stieltjesFunction a = 0 ∧ hG.stieltjesFunction a = 0 := by
    rw [hF.stieltjesFunction_eq,hG.stieltjesFunction_eq]
    have he : ∀ᶠ t : ℝ in 𝓝[>] a, t < 0 := nhdsWithin_le_nhds (Iio_mem_nhds ha)
    have hF0 : Tendsto F (𝓝[>] a) (𝓝 0) :=
      tendsto_const_nhds.congr' (he.mono fun t ht => (h0 t ht.le).1.symm)
    have hG0 : Tendsto G (𝓝[>] a) (𝓝 0) :=
      tendsto_const_nhds.congr' (he.mono fun t ht => (h0 t ht.le).2.symm)
    exact ⟨rightLim_eq_of_tendsto hF0,rightLim_eq_of_tendsto hG0⟩
  have hPos (a : ℝ) (ha : 0 ≤ a) : hF.stieltjesFunction a = c+hG.stieltjesFunction a := by
    rw [hF.stieltjesFunction_eq,hG.stieltjesFunction_eq]
    have he : ∀ᶠ t : ℝ in 𝓝[>] a, t ∈ Ioi a := self_mem_nhdsWithin
    refine rightLim_eq_of_tendsto ((hG.tendsto_rightLim a).const_add c |>.congr' ?_)
    exact he.mono (fun t ht => (hShift t (ha.trans_lt ht)).symm)
  apply Measure.ext_of_Ioc
  intro a b hab
  rw [Measure.add_apply,StieltjesFunction.measure_Ioc,StieltjesFunction.measure_Ioc,Measure.smul_apply,
    Measure.dirac_apply' _ measurableSet_Ioc]
  by_cases ha : a < 0
  · by_cases hb : b < 0
    · rw [(hNeg a ha).1,(hNeg a ha).2,(hNeg b hb).1,(hNeg b hb).2]
      simp [show (0 : ℝ) ∉ Ioc a b from fun h => hb.not_ge h.2]
    · have hbn := le_of_not_gt hb
      rw [(hNeg a ha).1,(hNeg a ha).2,hPos b hbn,sub_zero,sub_zero]
      have hg0 : 0 ≤ hG.stieltjesFunction b := by
        rw [←(hNeg a ha).2]
        exact hG.stieltjesFunction.mono hab.le
      rw [ENNReal.ofReal_add hc hg0,add_comm]
      simp [show (0 : ℝ) ∈ Ioc a b from ⟨ha,hbn⟩]
  · have han := le_of_not_gt ha
    rw [hPos a han,hPos b (han.trans hab.le)]
    simp [show (0 : ℝ) ∉ Ioc a b from fun h => ha h.1]
