-- Prove2me | solution 1 for MeasureTheory.isStoppingTime_debut
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:55:44.107629+00:00
-- url     : https://prove2.me/submissions/8fbc3e69-5b05-4e36-8fe4-201a9d534d9c

import Definitions.hex_e0.hex_52.Def_BrownianMotion_Choquet_Debut_F001
import Definitions.hex_db.hex_2b.Def_BrownianMotion_Choquet_Debut_F002
import Theorems.hex_be.hex_f1.Thm_MeasureTheory_Capacity_mono
import Theorems.hex_e2.hex_a7.Thm_MeasureTheory_ProgMeasurableSet_measurableSet_debut_lt
import Theorems.hex_e4.hex_7b.Thm_MeasureTheory_ProgMeasurableSet_measurableSet_preimage_prodMk
import Theorems.hex_29.hex_b7.Thm_MeasureTheory_debut_eq_iff_of_nhdsGT_eq_bot
import Theorems.hex_fa.hex_5a.Thm_MeasureTheory_le_debut
open Filter
open scoped ENNReal NNReal Topology
open MeasureTheory
variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
theorem solution [MeasurableSpace ι] [ConditionallyCompleteLinearOrder ι]
    [TopologicalSpace ι] [OrderTopology ι] [PolishSpace ι] [BorelSpace ι]
    (P : Measure Ω) [SFinite P]
    {𝓕 : Filtration ι mΩ} [𝓕.IsComplete P] [𝓕.IsRightContinuous]
    {E : Set (ι × Ω)} (hE : ProgMeasurableSet E 𝓕) (n : ι) :
    IsStoppingTime 𝓕 (debut E n) := by
  intro t
  rcases lt_or_ge t n with htn | hnt
  · have he : {ω | debut E n ω ≤ t} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro ω hω
      exact (not_le_of_gt ((show (t : WithTop ι) < n by exact_mod_cast htn).trans_le (le_debut ω))) hω
    rw [he]
    exact @MeasurableSet.empty Ω (𝓕 t)
  by_cases ht_gt : (𝓝[>] t).NeBot
  swap
  · have h_eq : {ω | debut E n ω ≤ t} = {ω | debut E n ω < t} ∪ {ω | (t, ω) ∈ E} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      rw [le_iff_lt_or_eq]
      rcases lt_or_ge (debut E n ω) t with h_lt | h_ge
      · simp [h_lt]
      congr!
      rw [debut_eq_iff_of_nhdsGT_eq_bot E hnt ?_ _ h_ge]
      simpa using ht_gt
    rw [h_eq]
    exact (hE.measurableSet_debut_lt P n t).union (hE.measurableSet_preimage_prodMk t)
  obtain ⟨s, hs_gt, hs_tendsto⟩ :=
    mem_closure_iff_seq_limit.mp (mem_closure_iff_nhdsWithin_neBot.mpr ht_gt)
  have h_exists_lt (u : ι) (hu : t < u) : ∃ i, s i < u :=
    Eventually.exists (f := atTop) (hs_tendsto.eventually_lt_const hu)
  have h_exists_lt' (u : WithTop ι) (hu : t < u) : ∃ i, s i < u := by
    refine Eventually.exists (f := atTop) ?_
    have hs_tendsto' : Tendsto (fun n ↦ (s n : WithTop ι)) atTop (𝓝 (t : WithTop ι)) :=
      WithTop.continuous_coe.continuousAt.tendsto.comp hs_tendsto
    exact hs_tendsto'.eventually_lt_const hu
  have h_eq_iInter : {ω | debut E n ω ≤ t} = ⋂ m, {ω | debut E n ω < s m} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h_le m ↦ h_le.trans_lt (mod_cast (hs_gt m)), fun h_lt ↦ ?_⟩
    refine le_of_forall_gt fun u hu ↦ ?_
    obtain ⟨i, hi⟩ : ∃ i, s i < u := h_exists_lt' u hu
    exact (h_lt i).trans hi
  rw [h_eq_iInter]
  have h_meas_lt m : MeasurableSet[𝓕 (s m)] {ω | debut E n ω < s m} :=
    hE.measurableSet_debut_lt P n (s m)
  have h𝓕_eq_iInf : 𝓕 t = ⨅ m, 𝓕 (s m) := by
    have ht_cont : 𝓕 t = 𝓕.rightCont t := by
      congr
      exact Filtration.IsRightContinuous.eq.symm
    rw [ht_cont, Filtration.rightCont_eq_of_neBot_nhdsGT]
    refine le_antisymm ?_ ?_
    · simp only [gt_iff_lt, le_iInf_iff]
      exact fun i ↦ iInf₂_le (s i) (hs_gt i)
    · simp only [gt_iff_lt, le_iInf_iff]
      intro i hti
      obtain ⟨m, hm⟩ := h_exists_lt i hti
      exact (iInf_le _ m).trans (𝓕.mono hm.le)
  rw [h𝓕_eq_iInf]
  simp only [MeasurableSpace.measurableSet_iInf]
  intro k
  have h_eq_k : ⋂ m, {ω | debut E n ω < s m} =
      ⋂ (m) (hm : s m ≤ s k), {ω | debut E n ω < s m} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun h m _ ↦ h m, fun h m ↦ ?_⟩
    rcases le_total (s m) (s k) with hmk | hkm
    · exact h m hmk
    · exact (h k le_rfl).trans_le (mod_cast hkm)
  rw [h_eq_k]
  refine MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun hm ↦ ?_
  exact 𝓕.mono hm _ (h_meas_lt m)
