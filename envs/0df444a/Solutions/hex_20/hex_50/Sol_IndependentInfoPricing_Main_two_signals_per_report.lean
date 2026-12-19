-- Prove2me | solution 1 for IndependentInfoPricing.Main.two_signals_per_report
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:37:47.365925+00:00
-- url     : https://prove2.me/submissions/2fa50302-2b79-4ab1-9253-6a54e885aeca

import Definitions.hex_5e.hex_d0.Def_IndependentInfoPricing_Main_Menus

open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

open IndependentInfoPricing.Main

variable {ι S : Type} [Fintype ι] [MeasurableSpace S]

private lemma best_event (E : Experiment ι S) (v : Values ι) :
    ∃ A : Set S, MeasurableSet A ∧ responsePayoff E v A = experimentValue E v ∧
      ∀ B : Set S, MeasurableSet B → responsePayoff E v B ≤ experimentValue E v := by
  classical
  have : ∀ i, IsProbabilityMeasure (E.law i) := E.probability
  let μ : SignedMeasure S := ∑ i, v i • (E.law i).toSignedMeasure
  have applyμ (A : Set S) (ha : MeasurableSet A) : μ A = responsePayoff E v A := by
    unfold μ responsePayoff
    generalize (Finset.univ : Finset ι) = T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, VectorMeasure.add_apply,
        VectorMeasure.smul_apply, ih, Measure.toSignedMeasure_apply_measurable ha]
      rfl
  obtain ⟨A, ha, hp, hn⟩ := μ.exists_compl_positive_negative
  rw [VectorMeasure.restrict_le_restrict_iff _ _ ha] at hp
  rw [VectorMeasure.restrict_le_restrict_iff _ _ ha.compl] at hn
  have hmax (B : Set S) (hb : MeasurableSet B) : responsePayoff E v B ≤ responsePayoff E v A := by
    rw [← applyμ B hb, ← applyμ A ha]
    have hi := hb.inter ha
    have h1 : 0 ≤ μ (A \ (B ∩ A)) := hp (ha.diff hi) Set.sdiff_subset
    have h2 : μ (B \ (B ∩ A)) ≤ 0 := hn (hb.diff hi) (by tauto_set)
    rw [VectorMeasure.of_sdiff hi ha Set.inter_subset_right] at h1
    rw [VectorMeasure.of_sdiff hi hb Set.inter_subset_left] at h2
    exact (sub_nonpos.mp h2).trans (sub_nonneg.mp h1)
  have he : responsePayoff E v A = experimentValue E v := by
    symm
    apply IsGreatest.csSup_eq
    refine ⟨⟨A, ha, rfl⟩, ?_⟩
    rintro _ ⟨B, hb, rfl⟩
    exact hmax B hb
  exact ⟨A, ha, he, fun B hb => (hmax B hb).trans he.le⟩

private lemma compressed_le (E : Experiment ι S) {A : Set S} (ha : MeasurableSet A) (v : Values ι) :
    binaryValue v (compress E A) ≤ experimentValue E v := by
  have : ∀ i, IsProbabilityMeasure (E.law i) := E.probability
  obtain ⟨_, _, _, hb⟩ := best_event E v
  refine max_le (max_le (hb A ha) ?_) (max_le ?_ ?_)
  · have he : 1 - compress E A = compress E Aᶜ := by
      funext i
      change 1 - (E.law i).real A = (E.law i).real Aᶜ
      rw [measureReal_compl ha]; simp [measureReal_def]
    rw [he]
    exact hb _ ha.compl
  · simpa [responsePayoff] using hb Set.univ MeasurableSet.univ
  · simpa [responsePayoff] using hb ∅ MeasurableSet.empty

theorem solution {Q : ℕ} {S : Type} [MeasurableSpace S]
    (m : ExperimentMechanism (Fin Q) S) (hm : ExperimentICIR m) (v : Values (Fin Q)) :
    ∃ A : Set S, MeasurableSet A ∧
      (∀ i, compress (m.experiment v) A i ∈ Set.Icc (0 : ℝ) 1) ∧
      responsePayoff (m.experiment v) v A = experimentValue (m.experiment v) v ∧
      binaryValue v (compress (m.experiment v) A) = experimentValue (m.experiment v) v ∧
      (∀ w, binaryValue w (compress (m.experiment v) A) ≤ experimentValue (m.experiment v) w) ∧
      GrossICIR (replacedGross m v (compress (m.experiment v) A)) m.price := by
  classical
  obtain ⟨A, ha, he, _⟩ := best_event (m.experiment v) v
  have h : ∀ w, binaryValue w (compress (m.experiment v) A) ≤ experimentValue (m.experiment v) w :=
    compressed_le _ ha
  have hv : binaryValue v (compress (m.experiment v) A) = experimentValue (m.experiment v) v := by
    refine le_antisymm (h v) ?_
    rw [← he]
    exact le_max_of_le_left (le_max_left _ _)
  refine ⟨A, ha, ?_, he, hv, h, ?_⟩
  · intro i
    have := (m.experiment v).probability i
    exact ⟨ENNReal.toReal_nonneg, measureReal_le_one⟩
  have truth (w : Values (Fin Q)) : replacedGross m v (compress (m.experiment v) A) w w =
      experimentValue (m.experiment w) w := by
    by_cases hw : w = v
    · subst w; simpa [replacedGross] using hv
    · simp [replacedGross, hw]
  constructor
  · intro w
    rw [truth]
    exact hm.2.2.1 w
  · intro w z
    rw [truth]
    refine le_trans ?_ (hm.2.2.2 w z)
    apply sub_le_sub_right
    by_cases hz : z = v
    · subst z; simpa [replacedGross] using h w
    · simp [replacedGross, hz]
