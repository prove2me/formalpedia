-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.stieltjesOffSupportImageCountable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:27:39.119313+00:00
-- url     : https://prove2.me/submissions/fbbafe36-a599-4e7f-a0eb-a4ee95ae71ce

import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (f : StieltjesFunction NNReal) :
    (f '' f.measure.supportᶜ).Countable := by
  obtain ⟨D,hD,hdense⟩ := exists_countable_dense NNReal
  apply (hD.image f).mono
  rintro y ⟨t,ht,rfl⟩
  have hU : f.measure.supportᶜ ∈ nhds t :=
    f.measure.isClosed_support.isOpen_compl.mem_nhds ht
  obtain ⟨b,htb,hb⟩ := exists_Ico_subset_of_mem_nhds hU ⟨t+1,by simp⟩
  obtain ⟨q,hqd,hq⟩ := hdense.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr htb)
  have hnull : f.measure (Ioc t q) = 0 := by
    apply le_antisymm _ bot_le
    calc
      f.measure (Ioc t q) ≤ f.measure (f.measure.supportᶜ) :=
        measure_mono (fun r hr => hb ⟨hr.1.le,hr.2.trans_lt hq.2⟩)
      _ = 0 := Measure.measure_compl_support
  rw [StieltjesFunction.measure_Ioc] at hnull
  have hle : f q ≤ f t := sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp hnull)
  exact ⟨q,hqd,le_antisymm hle (f.mono hq.1.le)⟩
