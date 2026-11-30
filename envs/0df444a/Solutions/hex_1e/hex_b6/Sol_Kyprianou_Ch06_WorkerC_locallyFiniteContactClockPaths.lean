-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.locallyFiniteContactClockPaths
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:12:15.261747+00:00
-- url     : https://prove2.me/submissions/68ab6e4e-c526-41d2-814b-0928818ad366

import Mathlib.Data.Set.Card
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Separation.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set Filter
open scoped NNReal Topology
set_option autoImplicit false

theorem solution (C : Set NNReal) (hfin : ∀ t : NNReal, (C ∩ Ioc 0 t).Finite)
    (M : Nat → NNReal) :
    let n := fun t : NNReal => (C ∩ Ioc 0 t).ncard
    let L := fun t : NNReal => ∑ i ∈ Finset.range (n t + 1), M i
    Monotone n ∧ n 0 = 0 ∧ Monotone L ∧ L 0 = M 0 ∧
      ∀ t : NNReal, ∀ᶠ u in nhdsWithin t (Ici t), n u = n t ∧ L u = L t := by
  dsimp only
  let n := fun t : NNReal => (C ∩ Ioc 0 t).ncard
  let L := fun t : NNReal => ∑ i ∈ Finset.range (n t + 1), M i
  have hn : Monotone n := by
    intro t u htu
    apply Set.ncard_le_ncard _ (hfin u)
    intro x hx
    exact ⟨hx.1,hx.2.1,hx.2.2.trans htu⟩
  have hz : n 0 = 0 := by simp [n]
  have hL : Monotone L := by
    intro t u htu
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.range_subset_range.mpr (Nat.succ_le_succ (hn htu))
    · intro i _ _
      exact zero_le
  refine ⟨hn,hz,hL,by simp [L,hz],?_⟩
  intro t
  let D := C ∩ Ioc t (t+1)
  have hD : D.Finite := (hfin (t+1)).subset (fun x hx =>
    ⟨hx.1,zero_le.trans_lt hx.2.1,hx.2.2⟩)
  have ht : t ∉ D := by simp [D]
  have hN : Dᶜ ∈ nhds t := hD.isClosed.isOpen_compl.mem_nhds ht
  have hN' : Iio (t+1) ∈ nhds t := Iio_mem_nhds (by simp)
  obtain ⟨b,htb,hb⟩ := exists_Ico_subset_of_mem_nhds
    (inter_mem hN hN') ⟨t+1,by simp⟩
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htb), self_mem_nhdsWithin] with u hu htu
  have he : C ∩ Ioc 0 u = C ∩ Ioc 0 t := by
    ext x
    constructor
    · intro hx
      refine ⟨hx.1,hx.2.1,?_⟩
      by_contra! hxt
      have hmem := hb ⟨hxt.le,hx.2.2.trans_lt hu⟩
      exact hmem.1 ⟨hx.1,hxt,hmem.2.le⟩
    · intro hx
      exact ⟨hx.1,hx.2.1,hx.2.2.trans htu⟩
  have hnu : n u = n t := congrArg Set.ncard he
  refine ⟨hnu, ?_⟩
  change (∑ i ∈ Finset.range (n u + 1), M i) =
    ∑ i ∈ Finset.range (n t + 1), M i
  rw [hnu]
