-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.rightEnvelopeCadlag
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T18:52:49.285166+00:00
-- url     : https://prove2.me/submissions/31b7189e-24e4-4129-befb-3706a28d6883

import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.LeftRight
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set Filter
open scoped NNReal Topology
set_option autoImplicit false

/-- The infimum over strictly later countable observations is a measurable
nondecreasing right-continuous envelope, with finite left limits.
No simultaneous path event on the raw product is required. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (d : Nat → NNReal) (hcofinal : ∀ t : NNReal, ∃ i, t < d i)
    (Y : Nat → Omega → NNReal) (hY : ∀ i, Measurable (Y i)) :
    let R : NNReal → Omega → NNReal :=
      fun t w => sInf ((fun i => Y i w) '' {i | t < d i})
    (∀ t, Measurable (R t)) ∧
    (∀ w, Monotone (fun t => R t w)) ∧
    (∀ w t, ContinuousWithinAt (fun u => R u w) (Ici t) t ∧
      (t = 0 ∨ ∃ a : NNReal, Tendsto (fun u => R u w) (nhdsWithin t (Iio t)) (nhds a))) := by
  classical
  dsimp only
  let R : NNReal → Omega → NNReal :=
    fun t w => sInf ((fun i => Y i w) '' {i | t < d i})
  have hn (t : NNReal) (w : Omega) :
      ((fun i => Y i w) '' {i | t < d i}).Nonempty := by
    obtain ⟨i,hi⟩ := hcofinal t
    exact ⟨Y i w,i,hi,rfl⟩
  have hm (w : Omega) : Monotone (fun t => R t w) := by
    intro s t hst
    apply csInf_le_csInf' (hn t w)
    rintro x ⟨i,hi,rfl⟩
    exact ⟨i,hst.trans_lt hi,rfl⟩
  refine ⟨?_,hm,?_⟩
  · intro t
    exact Measurable.sInf (Set.to_countable _) (fun i _ => hY i)
  · intro w t
    have hR : sInf ((fun u => R u w) '' Ioi t) = R t w := by
      have hne : ((fun u => R u w) '' Ioi t).Nonempty :=
        ⟨R (t+1) w,t+1,show t+1 ∈ Ioi t from lt_add_of_pos_right t zero_lt_one,rfl⟩
      apply le_antisymm
      · apply le_csInf (hn t w)
        rintro x ⟨i,hi,rfl⟩
        obtain ⟨u,hu,hui⟩ := exists_between (show t < d i from hi)
        exact (csInf_le' (mem_image_of_mem _ (show u ∈ Ioi t from hu))).trans
          (csInf_le' (mem_image_of_mem _ (show i ∈ {j | u < d j} from hui)))
      · apply le_csInf hne
        rintro x ⟨u,hu,rfl⟩
        exact hm w hu.le
    refine ⟨continuousWithinAt_Ioi_iff_Ici.mp ?_,Or.inr ⟨_,(hm w).tendsto_nhdsLT t⟩⟩
    simpa only [ContinuousWithinAt,hR] using (hm w).tendsto_nhdsGT t
