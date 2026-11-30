-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.finiteContactThresholdAttained
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:40:25.787185+00:00
-- url     : https://prove2.me/submissions/a51a1f68-5a25-4caa-a689-4e37fa35fc8e

import Theorems.hex_1e.hex_b6.Thm_Kyprianou_Ch06_WorkerC_locallyFiniteContactClockPaths
import Mathlib.Data.Set.Card
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set Filter
open scoped NNReal Topology
set_option autoImplicit false

theorem solution (C : Set NNReal) (hfin : ∀ t : NNReal, (C ∩ Ioc 0 t).Finite)
    (n : Nat) (hn : 0 < n) (u : NNReal)
    (hu : sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
      {t | n ≤ (C ∩ Ioc 0 t).ncard}) = (u : WithTop NNReal)) :
    0 < u ∧ u ∈ C ∧ (C ∩ Ioc 0 u).ncard = n ∧
      ∀ v : NNReal, v < u → (C ∩ Ioc 0 v).ncard < n := by
  classical
  let N (t : NNReal) := (C ∩ Ioc 0 t).ncard
  obtain ⟨hm,h0,_,_,hr⟩ :=
    Kyprianou.Ch06.WorkerC.locallyFiniteContactClockPaths C hfin (fun _ => 0)
  have hbefore (v : NNReal) (hv : v < u) : N v < n := by
    by_contra! h
    have hle := sInf_le (show (v : WithTop NNReal) ∈
      (fun t : NNReal => (t : WithTop NNReal)) '' {t | n ≤ N t}
      from ⟨v,h,rfl⟩)
    change sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | n ≤ N t}) ≤
      (v : WithTop NNReal) at hle
    rw [hu] at hle
    exact (not_le_of_gt hv) (WithTop.coe_le_coe.mp hle)
  have hafter (v : NNReal) (hv : u < v) : n ≤ N v := by
    by_contra! h
    have hle : (v : WithTop NNReal) ≤
        sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | n ≤ N t}) := by
      apply le_sInf
      rintro _ ⟨t,ht,rfl⟩
      apply WithTop.coe_le_coe.mpr
      by_contra! htv
      exact (not_le_of_gt ((hm htv.le).trans_lt h)) ht
    rw [hu] at hle
    exact (not_le_of_gt hv) (WithTop.coe_le_coe.mp hle)
  have hnu : n ≤ N u := by
    have hN : {v : NNReal | N v = N u} ∈ nhdsWithin u (Ici u) :=
      (hr u).mono (fun _ h => h.1)
    have hI : ∃ v : NNReal, u < v ∧ N v = N u := by
      obtain ⟨V,hV,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hN
      obtain ⟨b,hub,hb⟩ := exists_Ico_subset_of_mem_nhds hV ⟨u+1,by simp⟩
      obtain ⟨v,huv,hvb⟩ := exists_between hub
      exact ⟨v,huv,hsub ⟨hb ⟨huv.le,hvb⟩,huv.le⟩⟩
    obtain ⟨v,hv,he⟩ := hI
    rw [← he]
    exact hafter v hv
  have hu0 : 0 < u := by
    by_contra! h
    have he : u = 0 := le_antisymm h zero_le
    have hz : N 0 = 0 := h0
    rw [he,hz] at hnu
    exact (not_le_of_gt hn) hnu
  let D := C ∩ Ioo 0 u
  have hD : D.Finite := (hfin u).subset (fun t ht => ⟨ht.1,ht.2.1,ht.2.2.le⟩)
  have hD0 : u ∉ D := by simp [D]
  obtain ⟨v,hvu,hv⟩ := exists_Ioc_subset_of_mem_nhds
    (hD.isClosed.isOpen_compl.mem_nhds hD0) ⟨0,hu0⟩
  have he : C ∩ Ioc 0 u ⊆ insert u (C ∩ Ioc 0 v) := by
    intro t ht
    by_cases htu : t = u
    · exact Or.inl htu
    · right
      refine ⟨ht.1,ht.2.1,?_⟩
      by_contra! hvt
      exact (hv ⟨hvt,ht.2.2⟩) ⟨ht.1,ht.2.1,lt_of_le_of_ne ht.2.2 htu⟩
  have hle : N u ≤ N v + 1 :=
    (Set.ncard_le_ncard he ((hfin v).insert u)).trans (Set.ncard_insert_le _ _)
  have hn' : N u = n := by have := hbefore v hvu; omega
  have huC : u ∈ C := by
    by_contra hc
    have hs : C ∩ Ioc 0 u ⊆ C ∩ Ioc 0 v := by
      intro t ht
      rcases he ht with heq | hm'
      · exact (hc (heq ▸ ht.1)).elim
      · exact hm'
    have hle' := Set.ncard_le_ncard hs (hfin v)
    change N u ≤ N v at hle'
    exact (not_le_of_gt (hbefore v hvu)) (hnu.trans hle')
  exact ⟨hu0,huC,hn',hbefore⟩
