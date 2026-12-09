-- Prove2me | solution 1 for Noba2021.Bridges.passageRightContinuousInLevel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:05:09.540009+00:00
-- url     : https://prove2.me/submissions/a02020bc-3e47-4920-b2df-d44757c87658

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (Y : ℝ≥0 → ℝ) (a : ℝ) :
    Tendsto (fun b : ℝ => (firstAbove (fun t (_ : Unit) => Y t) b () : ℝ≥0∞))
      (𝓝[>]a) (𝓝 (firstAbove (fun t (_ : Unit) => Y t) a () : ℝ≥0∞)) := by
  let T (b : ℝ) : ℝ≥0∞ := firstAbove (fun t (_ : Unit) => Y t) b ()
  have hM : Monotone T := by
    intro x y hxy
    apply sInf_le_sInf
    rintro z ⟨t,ht,hy,rfl⟩
    exact ⟨t,ht,hxy.trans_lt hy,rfl⟩
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro l hl
    filter_upwards [self_mem_nhdsWithin] with b hb
    exact hl.trans_le (hM hb.le)
  · intro u hu
    change sInf {t : WithTop ℝ≥0 | ∃ s : ℝ≥0, 0 < s ∧ a < Y s ∧ t = (s:WithTop ℝ≥0)} < u at hu
    obtain ⟨_,⟨t,ht,hYa,rfl⟩,htu⟩ := sInf_lt_iff.mp hu
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hYa)] with b hb
    exact (sInf_le (show (t:WithTop ℝ≥0) ∈
      {s | ∃ v : ℝ≥0, 0 < v ∧ b < Y v ∧ s = (v:WithTop ℝ≥0)} from ⟨t,ht,hb,rfl⟩)).trans_lt htu
