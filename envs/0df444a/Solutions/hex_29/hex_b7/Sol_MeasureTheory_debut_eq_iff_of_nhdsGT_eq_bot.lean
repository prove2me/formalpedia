-- Prove2me | solution 1 for MeasureTheory.debut_eq_iff_of_nhdsGT_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:23:27.63657+00:00
-- url     : https://prove2.me/submissions/7d20febd-81c0-48eb-9e28-7da7246aff19

import Definitions.hex_e0.hex_52.Def_BrownianMotion_Choquet_Debut_F001


/-
Copyright (c) 2025 Lorenzo Luccioli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lorenzo Luccioli, Rémy Degenne
-/

open Filter
open scoped ENNReal NNReal Topology

open MeasureTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
theorem solution
    [ConditionallyCompleteLinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
    (E : Set (ι × Ω)) {n t : ι} (hnt : n ≤ t) (ht : 𝓝[>] t = ⊥) (ω : Ω)
    (h_ge : t ≤ debut E n ω) :
    debut E n ω = t ↔ (t, ω) ∈ E := by
                                              
  simp only [debut, hittingAfter] at h_ge ⊢
  split_ifs with h_exists
  swap
  · simp only [not_exists, not_and] at h_exists
    simp only [WithTop.top_ne_coe, false_iff]
    exact h_exists t hnt
  simp only [h_exists, ↓reduceIte, WithTop.coe_le_coe, WithTop.coe_inj] at h_ge ⊢
  refine ⟨fun h_eq ↦ ?_, fun h_mem ↦ ?_⟩
  · rw [nhdsGT_eq_bot_iff] at ht
    cases ht with
    | inl ht =>
      obtain ⟨j, hj⟩ := h_exists
      suffices htj : t ≤ j by
        have htj_eq := le_antisymm htj (ht j)
        simpa [htj_eq] using hj.2
      refine h_ge.trans ?_
      refine csInf_le ?_ hj
      exact ⟨n, by simp [mem_lowerBounds]; grind⟩
    | inr ht =>
      obtain ⟨u, htu, hu⟩ := ht
      simp only [not_lt] at hu
      by_contra h_notMem
      suffices u ≤ sInf {j | n ≤ j ∧ (j, ω) ∈ E} by
        refine not_le.mpr htu ?_
        rwa [h_eq] at this
      refine le_csInf h_exists fun j hj ↦ ?_
      refine hu (lt_of_le_of_ne ?_ ?_)
      · rw [le_csInf_iff] at h_ge
        · exact h_ge j hj
        · exact ⟨n, by simp [mem_lowerBounds]; grind⟩
        · exact h_exists
      · intro htj_eq
        simp only [Set.mem_ofPred_eq, ← htj_eq] at hj
        exact h_notMem hj.2
  · refine le_antisymm ?_ h_ge
    refine csInf_le ?_ ⟨hnt, h_mem⟩
    exact ⟨n, by simp [mem_lowerBounds]; grind⟩
