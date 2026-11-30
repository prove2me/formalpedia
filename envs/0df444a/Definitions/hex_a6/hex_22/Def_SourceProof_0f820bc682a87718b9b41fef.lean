-- Prove2me | Definitions.hex_a6.hex_22.Def_SourceProof_0f820bc682a87718b9b41fef
-- name    : SourceProof_0f820bc682a87718b9b41fef
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:35:53.877811+00:00
-- url     : https://prove2.me/theorems/a62267e1-c9df-4932-bd1e-1787d37ca806
-- title:
--   Source proof: sum set Integral sub le aux
-- statement:
--   This module preserves the source proof of sum set Integral sub le aux in the Basic development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Quasimartingale/Basic.lean#L90-L176

import Definitions.hex_df.hex_ee.Def_SourceProof_f0bb171146dcb9822fdb5280

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Real quasimartingales -/

@[expose] public section

open MeasureTheory
open scoped Function ProbabilityTheory.SimpleProcess

namespace ProbabilityTheory

variable {ι Ω : Type*} [LinearOrder ι] [OrderBot ι]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {μ : Measure Ω}
  {X : ι → Ω → ℝ}

/-! ### Almost-sure regularity along countable time sets -/

-- todo: to be superceded by a more general `IsQuasimartingale`

/-! ### Martingales and submartingales are quasimartingales -/


theorem _root_.Prove2MeSourceProof.h_0f820bc682a87718b9b41fef
    [SigmaFiniteFiltration μ 𝓕] (hX : Submartingale X 𝓕 μ) (A : ι × ι → Set Ω)
    (I : Finset (ι × ι)) :
    ∀ t, (∀ p ∈ I, p.1 ≤ p.2) → (∀ p ∈ I, MeasurableSet[𝓕 p.1] (A p)) →
      Set.PairwiseDisjoint ↑I (fun p : ι × ι ↦ Set.Ioc p.1 p.2 ×ˢ A p) →
      ∑ p ∈ I, (∫ ω in A p, X (min p.2 t) ω ∂μ - ∫ ω in A p, X (min p.1 t) ω ∂μ)
        ≤ μ[X t] - μ[X ⊥] := by
  classical
  induction I using Finset.induction_on_max_value (fun p : ι × ι ↦ p.1) with
  | empty =>
    intro t _ _ _
    have h := hX.setIntegral_le (bot_le : ⊥ ≤ t) MeasurableSet.univ
    simpa using h
  | insert q I hqI hq_max ih =>
    intro t hle hA hdisj
    set s := q.1 with hs
    have hle_s : ∀ p ∈ insert q I, p.1 ≤ s := by
      intro p hp
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact le_rfl
      · exact hq_max p hp
    -- the part of the sum before time `s`
    have h_before : ∑ p ∈ insert q I, (∫ ω in A p, X (min p.2 (min s t)) ω ∂μ
        - ∫ ω in A p, X (min p.1 (min s t)) ω ∂μ) ≤ μ[X (min s t)] - μ[X ⊥] := by
      rw [Finset.sum_insert hqI]
      have hq0 : ∫ ω in A q, X (min q.2 (min s t)) ω ∂μ
          - ∫ ω in A q, X (min q.1 (min s t)) ω ∂μ = 0 := by
        have hq2 : min q.2 (min s t) = min q.1 (min s t) := by
          rw [← min_assoc, ← min_assoc, min_eq_right (hle q (Finset.mem_insert_self q I)),
            min_self]
        rw [hq2, sub_self]
      rw [hq0, zero_add]
      exact ih (min s t) (fun p hp ↦ hle p (Finset.mem_insert_of_mem hp))
        (fun p hp ↦ hA p (Finset.mem_insert_of_mem hp))
        (hdisj.subset (by simp))
    -- the part of the sum after time `s`
    have h_after : ∑ p ∈ insert q I, (∫ ω in A p, X (min p.2 t) ω ∂μ
        - ∫ ω in A p, X (min p.2 (min s t)) ω ∂μ) ≤ μ[X t] - μ[X (min s t)] := by
      rcases le_total t s with hts | hst
      · simp [min_eq_right hts]
      rw [min_eq_left hst]
      let J := (insert q I).filter (fun p ↦ s < p.2)
      have hJ_sub : J ⊆ insert q I := Finset.filter_subset _ _
      have hJ_meas : ∀ p ∈ J, MeasurableSet[𝓕 s] (A p) :=
        fun p hp ↦ 𝓕.mono (hle_s p (hJ_sub hp)) _ (hA p (hJ_sub hp))
      have hJ_disj : Set.Pairwise (↑J) (Disjoint on A) := by
        intro p hp p' hp' hpp'
        have hpJ := Finset.mem_filter.1 hp
        have hpJ' := Finset.mem_filter.1 hp'
        have h := hdisj hpJ.1 hpJ'.1 hpp'
        simp only [Function.onFun, Set.disjoint_prod] at h ⊢
        refine h.resolve_left ?_
        rw [Set.not_disjoint_iff]
        refine ⟨min p.2 p'.2, ⟨?_, min_le_left _ _⟩, ⟨?_, min_le_right _ _⟩⟩
        · exact (hle_s p hpJ.1).trans_lt (lt_min hpJ.2 hpJ'.2)
        · exact (hle_s p' hpJ'.1).trans_lt (lt_min hpJ.2 hpJ'.2)
      calc ∑ p ∈ insert q I, (∫ ω in A p, X (min p.2 t) ω ∂μ - ∫ ω in A p, X (min p.2 s) ω ∂μ)
      _ ≤ ∑ p ∈ J, (∫ ω in A p, X t ω ∂μ - ∫ ω in A p, X s ω ∂μ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun p hp ↦ ?_
        split_ifs with hsp
        · rw [min_eq_right hsp.le]
          refine sub_le_sub_right (hX.setIntegral_le (min_le_right _ _) ?_) _
          exact 𝓕.mono (le_min (hle p hp) ((hle_s p hp).trans hst)) _ (hA p hp)
        · rw [min_eq_left ((not_lt.1 hsp).trans hst), min_eq_left (not_lt.1 hsp), sub_self]
      _ = ∫ ω in ⋃ p ∈ J, A p, X t ω ∂μ - ∫ ω in ⋃ p ∈ J, A p, X s ω ∂μ := by
        rw [Finset.sum_sub_distrib,
          integral_biUnion_finset J (fun p hp ↦ 𝓕.le _ _ (hJ_meas p hp)) hJ_disj
            (fun _ _ ↦ (hX.integrable t).integrableOn),
          integral_biUnion_finset J (fun p hp ↦ 𝓕.le _ _ (hJ_meas p hp)) hJ_disj
            (fun _ _ ↦ (hX.integrable s).integrableOn)]
      _ ≤ μ[X t] - μ[X s] :=
        (_root_.Prove2MeSourceProof.h_f0bb171146dcb9822fdb5280 (hX := hX)) hst (Finset.measurableSet_biUnion _ hJ_meas)
    calc ∑ p ∈ insert q I, (∫ ω in A p, X (min p.2 t) ω ∂μ - ∫ ω in A p, X (min p.1 t) ω ∂μ)
    _ = ∑ p ∈ insert q I, (∫ ω in A p, X (min p.2 (min s t)) ω ∂μ
          - ∫ ω in A p, X (min p.1 (min s t)) ω ∂μ)
        + ∑ p ∈ insert q I, (∫ ω in A p, X (min p.2 t) ω ∂μ
          - ∫ ω in A p, X (min p.2 (min s t)) ω ∂μ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [← min_assoc p.1, min_eq_left (hle_s p hp)]
      ring
    _ ≤ (μ[X (min s t)] - μ[X ⊥]) + (μ[X t] - μ[X (min s t)]) := add_le_add h_before h_after
    _ = μ[X t] - μ[X ⊥] := by ring
end ProbabilityTheory


