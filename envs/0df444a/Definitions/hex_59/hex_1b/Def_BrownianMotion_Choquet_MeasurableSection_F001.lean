-- Prove2me | Definitions.hex_59.hex_1b.Def_BrownianMotion_Choquet_MeasurableSection_F001
-- name    : BrownianMotion_Choquet_MeasurableSection_F001
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:51:22.981999+00:00
-- url     : https://prove2.me/theorems/591bf603-9016-52ac-9b2a-dcab103c15e7
-- title:
--   BrownianMotion definitions: Measurable Section
-- statement:
--   This module preserves the definitions and supporting declarations in the Measurable Section development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Choquet/MeasurableSection.lean#L199-L410

import Definitions.hex_79.hex_0c.Def_BrownianMotion_Choquet_AnalyticSet_F000
import Definitions.hex_b5.hex_65.Def_BrownianMotion_Choquet_MeasurableSection_F000
import Definitions.hex_4f.hex_b4.Def_SourceProof_071b71aab389525f95f6458b
import Definitions.hex_62.hex_79.Def_SourceProof_091a8bfe3985bbe32aaccaca
import Definitions.hex_fa.hex_7f.Def_SourceProof_3315244f5ae39e20c7cf2d7f
import Definitions.hex_75.hex_ad.Def_SourceProof_78827b7b27b6a2e5d2e1bccb
import Definitions.hex_38.hex_64.Def_SourceProof_8cbe83913733b5ac99ed4616
import Definitions.hex_1d.hex_26.Def_SourceProof_aee8581456b597e1b13f09e0
import Definitions.hex_5b.hex_ca.Def_SourceProof_c5bef22fdfae556808c6e7b4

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

/-- A step in the construction of a measurable section: a measurable section of the part of `s`
above `{τn = ⊤}`, defined on a set of at least half the measure of the projection of that part. -/
private lemma exists_step (hs : IsPavingAnalytic {t | MeasurableSet t} s)
    (τn : {τ : Ω → WithTop ℝ≥0 // Measurable τ}) :
    ∃ τ : Ω → WithTop ℝ≥0, Measurable τ ∧ (∀ ω, τ ω ≠ ⊤ → ((τ ω).untopA, ω) ∈ s) ∧
      μ {ω | debut (s ∩ {(_, ω) | τn.1 ω = ⊤}) 0 ω ≠ ⊤} / 2 ≤ μ {ω | τ ω ≠ ⊤} ∧
      debut (s ∩ {(_, ω) | τn.1 ω = ⊤}) 0 ≤ τ := by
  set A := s ∩ {(_, ω) | τn.1 ω = ⊤}
  by_cases h0 : μ {ω | debut A 0 ω ≠ ⊤} = 0
  · exact ⟨fun _ ↦ ⊤, measurable_const, by simp, by simp [h0], fun _ ↦ le_top⟩
  obtain ⟨τ, hτ, hτ_mem, hτ_le, hτ_ge⟩ := _root_.Prove2MeSourceProof.h_8cbe83913733b5ac99ed4616
    ((_root_.Prove2MeSourceProof.h_3315244f5ae39e20c7cf2d7f (hs := hs)) (_root_.Prove2MeSourceProof.h_aee8581456b597e1b13f09e0 τn.2)) (μ {ω | debut A 0 ω ≠ ⊤} / 2)
    (by rw [← setOf_debut_zero_ne_top_eq]; exact ENNReal.half_lt_self h0 (by simp))
  exact ⟨τ, hτ, fun ω hω ↦ (hτ_mem ω hω).1, hτ_le, hτ_ge⟩
variable (μ) in
/-- A step in the construction of a measurable section. -/
private noncomputable
def step (hs : IsPavingAnalytic {t | MeasurableSet t} s)
    (τn : {τ : Ω → WithTop ℝ≥0 // Measurable τ}) :
    {τ : Ω → WithTop ℝ≥0 // Measurable τ} :=
  ⟨(exists_step (μ := μ) hs τn).choose, (exists_step (μ := μ) hs τn).choose_spec.1⟩
@[fun_prop]
private lemma measurable_step {hs : IsPavingAnalytic {t | MeasurableSet t} s}
    (τn : {τ : Ω → WithTop ℝ≥0 // Measurable τ}) :
    Measurable (step μ hs τn).1 :=
  (step μ hs τn).2
private lemma step_mem {hs : IsPavingAnalytic {t | MeasurableSet t} s}
    {τn : {τ : Ω → WithTop ℝ≥0 // Measurable τ}} {ω : Ω} (hω : (step μ hs τn).1 ω ≠ ⊤) :
    (((step μ hs τn).1 ω).untopA, ω) ∈ s :=
  (exists_step (μ := μ) hs τn).choose_spec.2.1 ω hω
private lemma measure_step_ne_top_ge {hs : IsPavingAnalytic {t | MeasurableSet t} s}
    {τn : {τ : Ω → WithTop ℝ≥0 // Measurable τ}} :
    μ {ω | debut (s ∩ {(_, ω) | τn.1 ω = ⊤}) 0 ω ≠ ⊤} / 2 ≤ μ {ω | (step μ hs τn).1 ω ≠ ⊤} :=
  (exists_step (μ := μ) hs τn).choose_spec.2.2.1
private lemma debut_le_step {hs : IsPavingAnalytic {t | MeasurableSet t} s}
    {τn : {τ : Ω → WithTop ℝ≥0 // Measurable τ}} {ω : Ω} :
    debut (s ∩ {(_, ω) | τn.1 ω = ⊤}) 0 ω ≤ (step μ hs τn).1 ω :=
  (exists_step (μ := μ) hs τn).choose_spec.2.2.2 ω
private lemma step_eq_top_of_ne_top {hs : IsPavingAnalytic {t | MeasurableSet t} s}
    {τn : {τ : Ω → WithTop ℝ≥0 // Measurable τ}} {ω : Ω} (hω : τn.1 ω ≠ ⊤) :
    (step μ hs τn).1 ω = ⊤ := by
  refine le_antisymm le_top ?_
  refine le_trans ?_ debut_le_step
  simp only [top_le_iff]
  rw [_root_.Prove2MeSourceProof.h_c5bef22fdfae556808c6e7b4]
  simp [hω]
variable (μ) in
/-- A sequence of auxiliary measurable sections constructed iteratively. -/
private noncomputable
def sectionSeq (hs : IsPavingAnalytic {t | MeasurableSet t} s) :
    ℕ → {τ : Ω → WithTop ℝ≥0 // Measurable τ}
| 0 => ⟨fun _ ↦ ⊤, measurable_const⟩
| n + 1 => ⟨(sectionSeq hs n).1 ⊓ (step μ hs (sectionSeq hs n)).1,
    (sectionSeq hs n).2.inf (step μ hs (sectionSeq hs n)).2⟩
private lemma sectionSeq_add_one (hs : IsPavingAnalytic {t | MeasurableSet t} s) (n : ℕ) :
    (sectionSeq μ hs (n + 1)).1 = (sectionSeq μ hs n).1 ⊓ (step μ hs (sectionSeq μ hs n)).1 := rfl
@[fun_prop]
private lemma measurable_sectionSeq (hs : IsPavingAnalytic {t | MeasurableSet t} s) (n : ℕ) :
    Measurable (sectionSeq μ hs n).1 := by
  induction n with
  | zero => simp [sectionSeq]
  | succ n ih =>
    simp only [sectionSeq_add_one]
    exact ih.inf (measurable_step (sectionSeq μ hs n))
private lemma antitone_sectionSeq (hs : IsPavingAnalytic {t | MeasurableSet t} s) :
    Antitone (sectionSeq μ hs) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [← Subtype.coe_le_coe]
  exact inf_le_left
private lemma sectionSeq_add_one_eq_of_ne_top (hs : IsPavingAnalytic {t | MeasurableSet t} s)
    {n : ℕ} {ω : Ω} (hω : (sectionSeq μ hs n).1 ω ≠ ⊤) :
    (sectionSeq μ hs (n + 1)).1 ω = (sectionSeq μ hs n).1 ω := by
  rw [sectionSeq_add_one]
  simp [step_eq_top_of_ne_top hω]
private lemma sectionSeq_eq_of_ne_top_of_ge (hs : IsPavingAnalytic {t | MeasurableSet t} s)
    {n m : ℕ} {ω : Ω} (hω : (sectionSeq μ hs n).1 ω ≠ ⊤) (hm : n ≤ m) :
    (sectionSeq μ hs m).1 ω = (sectionSeq μ hs n).1 ω := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hmn h_eq => rw [sectionSeq_add_one_eq_of_ne_top, h_eq]; rwa [h_eq]
private lemma measure_sectionSeq_add_one_ne_top (hs : IsPavingAnalytic {t | MeasurableSet t} s)
    (n : ℕ) :
    μ {ω | (sectionSeq μ hs (n + 1)).1 ω ≠ ⊤} =
      μ {ω | (sectionSeq μ hs n).1 ω ≠ ⊤} + μ {ω | (step μ hs (sectionSeq μ hs n)).1 ω ≠ ⊤} := by
  rw [← measure_union]
  · congr 1
    ext ω
    rw [sectionSeq_add_one]
    simp only [Pi.inf_apply, ne_eq, inf_eq_top_iff, not_and]
    grind
  · rw [Set.disjoint_iff_inter_eq_empty]
    ext ω
    simp only [ne_eq, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      not_and, Decidable.not_not]
    exact step_eq_top_of_ne_top
  · exact ((measurableSet_singleton _).preimage (by fun_prop)).compl
private lemma measure_sectionSeq_add_one_ne_top_ge (hs : IsPavingAnalytic {t | MeasurableSet t} s)
    (n : ℕ) :
    μ {ω | (sectionSeq μ hs n).1 ω ≠ ⊤} +
        μ {ω | debut s 0 ω ≠ ⊤ ∧ (sectionSeq μ hs n).1 ω = ⊤} / 2 ≤
      μ {ω | (sectionSeq μ hs (n + 1)).1 ω ≠ ⊤} := by
  rw [measure_sectionSeq_add_one_ne_top]
  gcongr
  convert measure_step_ne_top_ge with ω
  · rfl
  simp [_root_.Prove2MeSourceProof.h_091a8bfe3985bbe32aaccaca]
private lemma measure_inter_eq_zero (hs : IsPavingAnalytic {t | MeasurableSet t} s) :
    μ {ω | debut s 0 ω ≠ ⊤ ∧ ⨅ n, (sectionSeq μ hs n).1 ω = ⊤} = 0 := by
  suffices μ {ω | ⨅ n, (sectionSeq μ hs n).1 ω ≠ ⊤} +
        μ {ω | debut s 0 ω ≠ ⊤ ∧ ⨅ n, (sectionSeq μ hs n).1 ω = ⊤} / 2 ≤
      μ {ω | ⨅ n, (sectionSeq μ hs n).1 ω ≠ ⊤} by
    conv_rhs at this => rw [← add_zero (μ {ω | ⨅ n, (sectionSeq μ hs n).1 ω ≠ ⊤})]
    rw [ENNReal.add_le_add_iff_left (by simp)] at this
    simpa using this
  have h_mono : Monotone fun n ↦ {ω | (sectionSeq μ hs n).1 ω ≠ ⊤} := by
    intro n m hnm
    simp only [Set.ofPred_subset_ofPred]
    intro ω hω
    refine ne_of_lt (lt_of_le_of_lt ?_ (Ne.lt_top hω))
    exact antitone_sectionSeq hs hnm ω
  refine le_of_tendsto_of_tendsto ?_ ?_
    (.of_forall (measure_sectionSeq_add_one_ne_top_ge hs (μ := μ))) (b := atTop)
  · refine Tendsto.add ?_ ?_
    · convert tendsto_measure_iUnion_atTop h_mono
      · rfl
      ext
      simp
    · refine ENNReal.Tendsto.div_const ?_ (by simp)
      convert tendsto_measure_iInter_atTop ?_ ?_ ?_
      · rfl
      · ext ω
        simp only [ne_eq, iInf_eq_top, Set.mem_setOf_eq, Set.mem_iInter]
        exact ⟨fun ⟨hd, h_seq⟩ i ↦ ⟨hd, h_seq i⟩, fun h ↦ ⟨(h 0).1, fun i ↦ (h i).2⟩⟩
      · infer_instance
      · intro n
        simp only [Set.ofPred_and]
        refine NullMeasurableSet.inter ?_ ?_
        · exact ((_root_.Prove2MeSourceProof.h_78827b7b27b6a2e5d2e1bccb (P := μ) (hs := hs)) 0 (measurableSet_singleton _)).compl
        · refine MeasurableSet.nullMeasurableSet ?_
          exact (measurableSet_singleton _).preimage (by fun_prop)
      · intro n m hnm
        simp only [ne_eq, Set.ofPred_subset_ofPred, and_imp]
        intro ω hω h_top
        refine ⟨hω, ?_⟩
        refine le_antisymm le_top ?_
        rw [← h_top]
        exact antitone_sectionSeq hs hnm ω
      · exact ⟨0, by simp⟩
  · simp only [ne_eq, iInf_eq_top, not_forall]
    convert tendsto_measure_iUnion_atTop ?_
    · rfl
    · ext ω
      simp only [Set.mem_setOf_eq, Set.mem_iUnion]
      refine ⟨fun ⟨n, hω⟩ ↦ ⟨n, ?_⟩, fun ⟨n, hω⟩ ↦ ⟨n + 1, hω⟩⟩
      refine ne_of_lt (lt_of_le_of_lt ?_ (Ne.lt_top hω))
      exact antitone_sectionSeq hs (by grind) ω
    · infer_instance
    · exact fun _ _ h ↦ h_mono (by grind)
private lemma iInf_sectionSeq_ne_top_of_debut_ne_top_ae
    (hs : IsPavingAnalytic {t | MeasurableSet t} s) :
    ∀ᵐ ω ∂μ, debut s 0 ω ≠ ⊤ → ⨅ n, (sectionSeq μ hs n).1 ω ≠ ⊤ := by
  rw [ae_iff]
  rw [← measure_inter_eq_zero hs (μ := μ)]
  congr with ω
  simp
private lemma debut_le_sectionSeq (hs : IsPavingAnalytic {t | MeasurableSet t} s) (n : ℕ) :
    debut s 0 ω ≤ (sectionSeq μ hs n).1 ω := by
  induction n with
  | zero => simp [sectionSeq]
  | succ n ih =>
    rw [sectionSeq_add_one]
    simp only [Pi.inf_apply, le_inf_iff, ih, true_and]
    refine le_trans ?_ debut_le_step
    exact _root_.Prove2MeSourceProof.h_071b71aab389525f95f6458b 0 Set.inter_subset_left ω
private lemma debut_ne_top_of_iInf_sectionSeq_ne_top (hs : IsPavingAnalytic {t | MeasurableSet t} s)
    (hω : ⨅ n, (sectionSeq μ hs n).1 ω ≠ ⊤) :
    debut s 0 ω ≠ ⊤ := by
  refine ne_of_lt (lt_of_le_of_lt ?_ hω.lt_top)
  simp only [le_iInf_iff]
  exact debut_le_sectionSeq hs
private lemma debut_ne_top_iff_ae (hs : IsPavingAnalytic {t | MeasurableSet t} s) :
    ∀ᵐ ω ∂μ, debut s 0 ω ≠ ⊤ ↔ ⨅ n, (sectionSeq μ hs n).1 ω ≠ ⊤ := by
  filter_upwards [iInf_sectionSeq_ne_top_of_debut_ne_top_ae hs (μ := μ)] with ω hω using
    ⟨fun h_debut ↦ hω h_debut, fun h_iInf ↦ debut_ne_top_of_iInf_sectionSeq_ne_top hs h_iInf⟩
private lemma sectionSeq_mem (hs : IsPavingAnalytic {t | MeasurableSet t} s)
    {n : ℕ} (hω : (sectionSeq μ hs n).1 ω ≠ ⊤) :
    (((sectionSeq μ hs n).1 ω).untopA, ω) ∈ s := by
  induction n with
  | zero => simp [sectionSeq] at hω
  | succ n ih =>
    by_cases hωn : (sectionSeq μ hs n).1 ω = ⊤
    · simp only [sectionSeq_add_one, Pi.inf_apply, hωn, le_top, inf_of_le_right] at hω ⊢
      exact step_mem hω
    · rw [sectionSeq_add_one_eq_of_ne_top hs hωn]
      exact ih hωn
/-! ### Measurable section theorem for a standard Borel space -/

end MeasureTheory


