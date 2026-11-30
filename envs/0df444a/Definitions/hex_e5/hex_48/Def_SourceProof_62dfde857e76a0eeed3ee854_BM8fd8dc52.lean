-- Prove2me | Definitions.hex_e5.hex_48.Def_SourceProof_62dfde857e76a0eeed3ee854_BM8fd8dc52
-- name    : SourceProof_62dfde857e76a0eeed3ee854_BM8fd8dc52
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:03:09.741148+00:00
-- url     : https://prove2.me/theorems/e548bfb9-2814-5eee-9433-4461c5cc19cb
-- title:
--   Source proof: exists tendsto
-- statement:
--   This module preserves the source proof of exists tendsto in the Kolmogorov Chentsov development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/KolmogorovChentsov.lean#L26-L82

import Definitions.hex_3e.hex_af.Def_BrownianMotion_Continuity_KolmogorovChentsovInequality_F000_BM8fd8dc52
import Definitions.hex_da.hex_1b.Def_BrownianMotion_Continuity_LimitModification_F001_BM8fd8dc52
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Topology.MetricSpace.HolderNorm

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Kolmogorov-Chentsov theorem

-/

@[expose] public section

open MeasureTheory Filter
open Metric (HasCoveringExponent)
open scoped ENNReal NNReal Topology Asymptotics

section aux

namespace UniformContinuousOn
theorem _root_.Prove2MeSourceProof.h_62dfde857e76a0eeed3ee854 {α β : Type*} [UniformSpace α] [FirstCountableTopology α]
    [UniformSpace β] [CompleteSpace β] {s t : Set α} (hs : Dense s) (ht : IsOpen t)
    {f : s → β} (hf : UniformContinuousOn f {x | ↑x ∈ t}) (a : α) (ha : a ∈ t) :
    ∃ c, Tendsto f (comap Subtype.val (𝓝 a)) (𝓝 c) := by
  have (u : ℕ → s) (hu : Tendsto (fun n ↦ (u n : α)) atTop (𝓝 a)) :
      ∃ c, Tendsto (f ∘ u) atTop (𝓝 c) := by
    refine cauchySeq_tendsto_of_complete ?_
    rw [cauchySeq_iff_tendsto]
    rw [UniformContinuousOn] at hf
    change Tendsto ((fun p ↦ (f p.1, f p.2)) ∘ (fun p : ℕ × ℕ ↦ (u p.1, u p.2))) atTop
      (uniformity β)
    refine hf.comp ?_
    rw [tendsto_inf]
    constructor
    · suffices hu_cauchy : CauchySeq u by rwa [cauchySeq_iff_tendsto] at hu_cauchy
      have h_cauchy := hu.cauchySeq
      rw [cauchySeq_iff] at h_cauchy
      rw [cauchySeq_iff, uniformity_subtype]
      simp only [mem_comap, forall_exists_index, and_imp] at h_cauchy ⊢
      intro V s hs hsV
      obtain ⟨N, hN⟩ := h_cauchy s hs
      exact ⟨N, fun k hNk l hNl ↦ hsV (hN k hNk l hNl)⟩
    · rw [tendsto_principal]
      have hut : ∀ᶠ n in atTop, (u n : α) ∈ t := hu.eventually_mem (ht.mem_nhds ha)
      simp only [eventually_atTop, Set.mem_prod, Set.mem_ofPred_eq, Prod.forall,
        Prod.exists, Prod.mk_le_mk, and_imp] at hut ⊢
      obtain ⟨N, hN⟩ := hut
      exact ⟨N, N, fun a b hNa hNb ↦ ⟨hN a hNa, hN b hNb⟩⟩
  choose c hc using this
  obtain ⟨u, hu⟩ : ∃ u : ℕ → s, Tendsto (fun n ↦ (u n : α)) atTop (𝓝 a) := by
    have has : a ∈ closure s := by simp [hs.closure_eq]
    rw [mem_closure_iff_seq_limit] at has
    obtain ⟨u, hu_mem, hu⟩ := has
    exact ⟨fun n ↦ ⟨u n, hu_mem n⟩, hu⟩
  refine ⟨c u hu, ?_⟩
  refine tendsto_of_seq_tendsto fun v hv' ↦ ?_
  have hv : Tendsto (fun n ↦ (v n : α)) atTop (𝓝 a) := by rwa [tendsto_comap_iff] at hv'
  refine (hc u hu).congr_uniformity ?_
  change Tendsto ((fun p ↦ (f p.1, f p.2)) ∘ (fun n ↦ (u n, v n))) atTop (uniformity β)
  rw [UniformContinuousOn] at hf
  refine hf.comp ?_
  have hu' : Tendsto u atTop (comap Subtype.val (𝓝 a)) := by rwa [tendsto_comap_iff]
  have hv' : Tendsto v atTop (comap Subtype.val (𝓝 a)) := by rwa [tendsto_comap_iff]
  refine Tendsto.mono_right (hu'.prodMk hv') ?_
  rw [le_inf_iff]
  constructor
  · rw [← Filter.comap_prodMap_prod, ← nhds_prod_eq, uniformity_subtype]
    refine comap_mono ?_
    exact nhds_le_uniformity a
  · simp only [le_principal_iff]
    rw [mem_prod_iff]
    simp_rw [Set.prod_subset_prod_iff]
    simp only [mem_comap]
    refine ⟨Subtype.val ⁻¹' t, ⟨t, ?_, subset_rfl⟩, Subtype.val ⁻¹' t, ⟨t, ?_, subset_rfl⟩, ?_⟩
    · exact ht.mem_nhds ha
    · exact ht.mem_nhds ha
    · grind
end UniformContinuousOn

end aux

namespace ProbabilityTheory

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω}
  {X : T → Ω → E} {c : ℝ≥0∞} {d p q : ℝ} {M β : ℝ≥0} {P : Measure Ω}
  {U : Set T}

section PseudoEMetricSpace

variable [PseudoEMetricSpace T] [PseudoEMetricSpace E]

section HolderSet

end HolderSet

variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [hE : Nonempty E]
  [SecondCountableTopology T]

variable [IsFiniteMeasure P]

end PseudoEMetricSpace

section EMetricSpace

variable [PseudoEMetricSpace T] [EMetricSpace E] [hE : Nonempty E]

variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
  [SecondCountableTopology T]

variable [IsFiniteMeasure P]

end EMetricSpace

end ProbabilityTheory


