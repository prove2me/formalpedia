-- Prove2me | Definitions.hex_05.hex_d5.Def_SourceProof_67f34694af5a650fd4434286
-- name    : SourceProof_67f34694af5a650fd4434286
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:43:47.832409+00:00
-- url     : https://prove2.me/theorems/05d53d25-12be-486e-b454-02dd6ee6c25a
-- title:
--   Source proof: exists null Measurable section measure ge
-- statement:
--   This module preserves the source proof of exists null Measurable section measure ge in the Measurable Section development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Choquet/MeasurableSection.lean#L66-L148

import Definitions.hex_b5.hex_65.Def_BrownianMotion_Choquet_MeasurableSection_F000
import Definitions.hex_6f.hex_46.Def_SourceProof_02a1f4756bdf15ea6c8bdfe6
import Definitions.hex_4f.hex_b4.Def_SourceProof_071b71aab389525f95f6458b
import Definitions.hex_5a.hex_bf.Def_SourceProof_0bc658594fc5ac12d04d80a2
import Definitions.hex_cd.hex_7a.Def_SourceProof_103468a46f66762e5ac5f424
import Definitions.hex_82.hex_3e.Def_SourceProof_19ba61c832cbc0657a8ac39a
import Definitions.hex_ef.hex_a2.Def_SourceProof_3353548746d550bf7cc7bf21
import Definitions.hex_7e.hex_eb.Def_SourceProof_3caa2c3eeee2a2854d11150d
import Definitions.hex_1c.hex_2a.Def_SourceProof_6a62b13dcf5fd73f33c5a81c
import Definitions.hex_3d.hex_77.Def_SourceProof_76e9a5bb456d4f286854c087
import Definitions.hex_75.hex_ad.Def_SourceProof_78827b7b27b6a2e5d2e1bccb
import Definitions.hex_33.hex_4a.Def_SourceProof_81911ac19e27b07398927fc5
import Definitions.hex_9e.hex_20.Def_SourceProof_951da63eacf044eca72f1a62
import Definitions.hex_7b.hex_d3.Def_SourceProof_bdb55f05753b978e089c8627
import Definitions.hex_10.hex_dc.Def_SourceProof_c7155d768e344a54dcf4e26b
import Definitions.hex_a8.hex_eb.Def_SourceProof_d048803e9286010d50f477be
import Definitions.hex_9f.hex_50.Def_SourceProof_ed430cc1ffd0c6ae4f0ca989
import Definitions.hex_ae.hex_04.Def_SourceProof_f6109ff6b0b7d9f6654e1e4c

open private setOf_debut_zero_ne_top_eq from Definitions.hex_b5.hex_65.Def_BrownianMotion_Choquet_MeasurableSection_F000
/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Measurable section theorems

Let `s` be a subset of `ℝ≥0 × Ω` that is analytic for the paving of measurable sets (for example a
measurable set) and let `μ` be an s-finite measure on `Ω`. We prove that there is a measurable
`τ : Ω → WithTop ℝ≥0` whose graph is contained in `s` where `τ ≠ ⊤`, and such that `τ ω ≠ ⊤` for
`μ`-almost every `ω` in the projection of `s` on `Ω`.

For a subset `s` of `𝓨 × Ω` with `𝓨` a nonempty standard Borel space, we obtain a measurable
`τ : Ω → 𝓨` and a measurable set `A`, almost everywhere equal to the projection of `s`, such that
`(τ ω, ω) ∈ s` for `ω ∈ A`.

## Main statements

* `MeasureTheory.IsPavingAnalytic.exists_measurable_section_left_nnreal`: measurable section
  theorem for an analytic subset of `ℝ≥0 × Ω`.
* `MeasureTheory.IsPavingAnalytic.exists_measurable_section_right_nnreal`: the same for an analytic
  subset of `Ω × ℝ≥0`.
* `MeasurableSet.exists_measurable_section_left_nnreal`,
  `MeasurableSet.exists_measurable_section_right_nnreal`: the same for measurable sets.
* `MeasureTheory.IsPavingAnalytic.exists_measurable_section_left`,
  `MeasureTheory.IsPavingAnalytic.exists_measurable_section_right`,
  `MeasurableSet.exists_measurable_section_left`, `MeasurableSet.exists_measurable_section_right`:
  measurable section theorems for subsets of `𝓨 × Ω` and `Ω × 𝓨`, with `𝓨` a nonempty standard
  Borel space.

## Implementation notes

The section is obtained as the infimum of a sequence of measurable sections: at each step, we use
Choquet's capacitability theorem to get a measurable section of the part of `s` above the set where
the previous sections are `⊤`, defined on a set of at least half the measure of the projection of
that part.

For a standard Borel space `𝓨`, we embed `𝓨` in `ℝ≥0` and use the result for `ℝ≥0`. The section
is a function `Ω → 𝓨` together with the measurable set on which it is a section, rather than a
function `Ω → Option 𝓨`, since `Option 𝓨` has no measurable space structure in Mathlib.

## References

* [S. He, J. Wang and J. Yan, *Semimartingale theory and stochastic calculus*][he2019semimartingale]
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {ω : Ω}
  {s : Set (ℝ≥0 × Ω)}

namespace MeasureTheory


theorem _root_.Prove2MeSourceProof.h_67f34694af5a650fd4434286 (hs : IsPavingAnalytic {t | MeasurableSet t} s)
    (a : ℝ≥0∞) (ha : a < μ (Prod.snd '' s)) :
    ∃ τ : Ω → WithTop ℝ≥0, NullMeasurable τ μ ∧ (∀ ω, τ ω ≠ ⊤ → ((τ ω).untopA, ω) ∈ s) ∧
      a ≤ μ {ω | τ ω ≠ ⊤} ∧ debut s 0 ≤ τ := by
  let I : MeasureTheory.Capacity (supClosure
      (Set.image2 (· ×ˢ ·) {t | MeasurableSet t} (insert ∅ {t | ∃ a b, Set.Icc a b = t}))) :=
    μ.capacity.compFst MeasurableSet.empty _root_.Prove2MeSourceProof.h_3353548746d550bf7cc7bf21
      (_root_.Prove2MeSourceProof.h_19ba61c832cbc0657a8ac39a ℝ≥0)
  have I_apply (t : Set (Ω × ℝ≥0)) : I t = μ (Prod.fst '' t) := rfl
  have I_apply_eq_debut (t : Set (Ω × ℝ≥0)) : I t = μ {ω | MeasureTheory.debut (Prod.swap '' t) 0 ω ≠ ⊤} := by
    rw [I_apply, setOf_debut_zero_ne_top_eq, Set.image_image]
    rfl
  have I_apply_swap (t : Set (ℝ≥0 × Ω)) : I (Prod.swap '' t) = μ (Prod.snd '' t) := by
    rw [I_apply, Set.image_image]
    rfl
  have hs_capa : MeasureTheory.IsCapacitable I (Prod.swap '' s) := by
    apply _root_.Prove2MeSourceProof.h_bdb55f05753b978e089c8627
    · refine subset_supClosure ?_
      exact ⟨∅, MeasurableSet.empty, ∅, by simp, by simp⟩
    · refine InfClosed.supClosure (_root_.Prove2MeSourceProof.h_76e9a5bb456d4f286854c087 ?_ ?_)
      · exact _root_.Prove2MeSourceProof.h_c7155d768e344a54dcf4e26b
      · exact _root_.Prove2MeSourceProof.h_103468a46f66762e5ac5f424
    · exact supClosed_supClosure
    have hs' : MeasureTheory.IsPavingAnalytic {t | MeasurableSet t} (Prod.swap '' s) := (_root_.Prove2MeSourceProof.h_81911ac19e27b07398927fc5 (hs := hs))
    rw [← _root_.Prove2MeSourceProof.h_f6109ff6b0b7d9f6654e1e4c] at hs'
    exact _root_.Prove2MeSourceProof.h_d048803e9286010d50f477be subset_supClosure hs'
  choose B hB_mem hB_subset hB_le using hs_capa
  have hB_compact a ha ω : IsCompact {t | (ω, t) ∈ B a ha} := by
    specialize hB_mem a ha
    rw [mem_countableInfClosure_iff_iInf] at hB_mem
    obtain ⟨A, hA, hB_eq⟩ := hB_mem
    simp only [← hB_eq, Set.iInf_eq_iInter, Set.mem_iInter]
    suffices ∀ n, IsCompact {t | (ω, t) ∈ A n} by
      refine IsCompact.of_isClosed_subset (s := {t | (ω, t) ∈ A 0}) (this 0) ?_ fun x ↦ by grind
      suffices IsClosed (⋂ n, {t | (ω, t) ∈ A n}) by convert this; ext; simp
      exact isClosed_iInter fun n ↦ (this n).isClosed
    intro n
    specialize hA n
    rw [_root_.Prove2MeSourceProof.h_951da63eacf044eca72f1a62] at hA
    choose t _ C hC hA_eq using hA
    simp only [hA_eq, Set.mem_iUnion, exists_prop]
    suffices IsCompact (⋃ i ∈ t, {u | (ω, u) ∈ C i}) by convert this; ext; simp
    refine Finset.isCompact_biUnion _ fun i hi ↦ ?_
    obtain ⟨D, hD, E, hE, hC_eq⟩ := hC i hi
    simp only [← hC_eq, Set.mem_prod]
    by_cases hωD : ω ∈ D
    · simp only [hωD, true_and]
      cases hE with
      | inl hE => simp [hE]
      | inr hE =>
        obtain ⟨a, b, rfl⟩ := hE
        exact isCompact_Icc
    · simp [hωD]
  rw [← I_apply_swap] at ha
  refine ⟨MeasureTheory.debut (Prod.swap '' B a ha) 0, ?_, ?_, ?_, ?_⟩
  · refine _root_.Prove2MeSourceProof.h_78827b7b27b6a2e5d2e1bccb ?_ _
    rw [Set.image_swap_eq_preimage_swap]
    refine _root_.Prove2MeSourceProof.h_ed430cc1ffd0c6ae4f0ca989 ?_
    simp only [Set.mem_ofPred_eq]
    refine MeasurableSet.preimage ?_ (by fun_prop)
    specialize hB_mem a ha
    refine _root_.Prove2MeSourceProof.h_0bc658594fc5ac12d04d80a2 hB_mem fun s hs ↦ ?_
    refine _root_.Prove2MeSourceProof.h_02a1f4756bdf15ea6c8bdfe6 hs fun s hs ↦ ?_
    refine _root_.Prove2MeSourceProof.h_6a62b13dcf5fd73f33c5a81c hs (fun _ ht ↦ ht) (fun t ht ↦ ?_)
    cases ht with
    | inl ht => simp [ht]
    | inr ht => obtain ⟨a, b, rfl⟩ := ht; exact measurableSet_Icc
  · intro ω hω
    suffices ((MeasureTheory.debut (Prod.swap '' B a ha) 0 ω).untopA, ω) ∈ Prod.swap '' B a ha by grind
    refine _root_.Prove2MeSourceProof.h_3caa2c3eeee2a2854d11150d ?_ hω
    convert (hB_compact a ha ω).isClosed with t
    simp only [Set.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq, ↓existsAndEq,
      true_and, exists_eq_right, and_iff_right_iff_imp]
    exact fun _ ↦ zero_le
  · specialize hB_le a ha
    rwa [I_apply_eq_debut] at hB_le
  · refine _root_.Prove2MeSourceProof.h_071b71aab389525f95f6458b 0 ?_
    simp only [Set.image_subset_iff]
    convert hB_subset _ _
    rw [Set.image_swap_eq_preimage_swap]
/-! ### Measurable section theorem for a standard Borel space -/

end MeasureTheory


