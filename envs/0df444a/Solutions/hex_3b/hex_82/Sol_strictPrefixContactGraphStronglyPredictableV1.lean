-- Prove2me | solution 1 for strictPrefixContactGraphStronglyPredictableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T13:55:46.40707+00:00
-- url     : https://prove2.me/submissions/f9057ffa-1f41-47f0-bcb1-c2f4b6d0f40b

import Theorems.hex_de.hex_48.Thm_MeasurableSet_measurableSet_debut_lt
import Theorems.hex_15.hex_ca.Thm_MeasureTheory_debut_lt_iff
import Mathlib.Topology.Instances.NNReal.Lemmas
import Theorems.hex_cb.hex_31.Thm_MeasureTheory_StronglyAdapted_isStronglyPredictable_of_leftContinuous
import Theorems.hex_fd.hex_db.Thm_strictPrefixSupLeftContinuousV1
import Theorems.hex_45.hex_0c.Thm_measurableStrictPrefixLastContactByDebutV1

open Set MeasureTheory Filter
open scoped NNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (hComplete : ∀ t, (P.trim (F.le t)).IsComplete)
    (E : Set (NNReal × Ω))
    (hGraph : ∀ t, @MeasurableSet (NNReal × Ω) (.prod inferInstance (F t))
      (E ∩ (Iic t ×ˢ univ)))
    (hZero : ∀ w, (0,w) ∈ E) :
    IsStronglyPredictable F (fun (t : NNReal) (w : Ω) => sSup {s : NNReal | s < t ∧ (s,w) ∈ E}) := by
  apply StronglyAdapted.isStronglyPredictable_of_leftContinuous
  · intro t
    let Q := P.trim (F.le t)
    letI : Q.IsComplete := hComplete t
    letI : IsFiniteMeasure Q := inferInstanceAs (IsFiniteMeasure (P.trim (F.le t)))
    have hf := @measurableStrictPrefixLastContactByDebutV1 Ω (F t) Q inferInstance inferInstance
      (E ∩ (Iic t ×ˢ univ)) (hGraph t) t
    have heq (w : Ω) : {s : NNReal | s < t ∧ (s,w) ∈ E ∩ (Iic t ×ˢ univ)} =
        {s : NNReal | s < t ∧ (s,w) ∈ E} := by
      ext s
      constructor
      · rintro ⟨hs, he⟩
        exact ⟨hs, he.1⟩
      · rintro ⟨hs, he⟩
        exact ⟨hs, he, hs.le, mem_univ w⟩
    exact (show @Measurable Ω NNReal (F t) _ _ from by simpa only [heq] using hf).stronglyMeasurable
  · intro w t
    by_cases ht : 0 < t
    · let A : Set NNReal := {s | (s,w) ∈ E}
      have heq (u : NNReal) : {s : NNReal | s < u ∧ (s,w) ∈ E} =
          {x : NNReal | ∃ s ∈ A, s < u ∧ id s = x} := by
        ext s
        constructor
        · rintro ⟨hs,he⟩
          exact ⟨s,he,hs,rfl⟩
        · rintro ⟨r,hr,hu,rfl⟩
          exact ⟨hu,hr⟩
      simp only [heq]
      exact strictPrefixSupLeftContinuousV1 id A (hZero w) t ht
        ⟨t, by rintro _ ⟨s, _, hs, rfl⟩; exact hs.le⟩
    · have htz : t = 0 := le_antisymm (le_of_not_gt ht) zero_le
      subst t
      simp [ContinuousWithinAt]

