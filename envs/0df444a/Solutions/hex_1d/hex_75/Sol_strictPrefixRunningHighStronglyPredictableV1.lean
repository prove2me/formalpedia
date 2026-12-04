-- Prove2me | solution 1 for strictPrefixRunningHighStronglyPredictableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T13:57:13.259868+00:00
-- url     : https://prove2.me/submissions/e24aa898-463a-491e-9295-2d42c1a4234e

import Theorems.hex_de.hex_48.Thm_MeasurableSet_measurableSet_debut_lt
import Theorems.hex_15.hex_ca.Thm_MeasureTheory_debut_lt_iff
import Theorems.hex_cb.hex_31.Thm_MeasureTheory_StronglyAdapted_isStronglyPredictable_of_leftContinuous
import Theorems.hex_fc.hex_dc.Thm_MeasureTheory_StronglyAdapted_isStronglyProgressive_of_rightContinuous
import Theorems.hex_fd.hex_db.Thm_strictPrefixSupLeftContinuousV1
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set Filter MeasureTheory
open scoped NNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (hComplete : ∀ t, (P.trim (F.le t)).IsComplete)
    (X : NNReal → Ω → ℝ) (hX : IsStronglyProgressive F X)
    (hb : ∀ (t : NNReal) (w : Ω), BddAbove {x : ℝ | ∃ s : NNReal, s < t ∧ X s w = x}) :
    IsStronglyPredictable F (fun t w => sSup {x : ℝ | ∃ s : NNReal, s < t ∧ X s w = x}) := by
  apply StronglyAdapted.isStronglyPredictable_of_leftContinuous
  · intro t
    let Q := P.trim (F.le t)
    letI : Q.IsComplete := hComplete t
    letI : IsFiniteMeasure Q := inferInstanceAs (IsFiniteMeasure (P.trim (F.le t)))
    suffices hm : @Measurable Ω ℝ (F t) inferInstance
        (fun w => sSup {x : ℝ | ∃ s : NNReal, s < t ∧ X s w = x}) from hm.stronglyMeasurable
    by_cases ht : 0 < t
    · apply measurable_of_Ioi
      intro a
      letI n : MeasurableSpace Ω := F t
      let i : Iic t × Ω → NNReal × Ω := Prod.map Subtype.val id
      have hi : MeasurableEmbedding i :=
        (MeasurableEmbedding.subtype_coe measurableSet_Iic).prodMap MeasurableEmbedding.id
      let S : Set (Iic t × Ω) := {q | a < X q.1 q.2}
      let D : Set (NNReal × Ω) := i '' S
      have hD : MeasurableSet D :=
        hi.measurableSet_image.mpr (measurableSet_lt measurable_const (hX t).measurable)
      have he : (fun w : Ω => sSup {x : ℝ | ∃ s : NNReal, s < t ∧ X s w = x}) ⁻¹' Ioi a =
          {w : Ω | debut D (0 : NNReal) w < t} := by
        ext w
        change a < sSup {x : ℝ | ∃ s : NNReal, s < t ∧ X s w = x} ↔ debut D (0 : NNReal) w < t
        rw [MeasureTheory.debut_lt_iff]
        constructor
        · intro ha
          have hne : ({x : ℝ | ∃ s : NNReal, s < t ∧ X s w = x}).Nonempty :=
            ⟨X 0 w,0,ht,rfl⟩
          obtain ⟨z,⟨s,hst,rfl⟩,hz⟩ := exists_lt_of_lt_csSup hne ha
          exact ⟨s,⟨zero_le,hst⟩,⟨(⟨s,hst.le⟩,w),hz,rfl⟩⟩
        · rintro ⟨s,hs,⟨q,hq,heq⟩⟩
          have hs' : ↑q.1 = s := congrArg Prod.fst heq
          have hw : q.2 = w := congrArg Prod.snd heq
          have hz : a < X s w := by simpa only [S, mem_ofPred_eq, ← hs', ← hw] using hq
          exact hz.trans_le (le_csSup (hb t w) ⟨s,hs.2,rfl⟩)
      rw [he]
      exact hD.measurableSet_debut_lt Q 0 t
    · have htz : t = 0 := le_antisymm (le_of_not_gt ht) zero_le
      subst t
      simp
  · intro w t
    by_cases ht : 0 < t
    · have heq (u : NNReal) : {x : ℝ | ∃ s ∈ (univ : Set NNReal), s < u ∧ X s w = x} =
          {x : ℝ | ∃ s : NNReal, s < u ∧ X s w = x} := by simp
      change Tendsto _ (𝓝[<] t) (𝓝 _)
      simpa only [heq] using strictPrefixSupLeftContinuousV1 (fun s => X s w)
        univ (mem_univ 0) t ht (by simpa only [heq] using hb t w)
    · have htz : t = 0 := le_antisymm (le_of_not_gt ht) zero_le
      subst t
      simp [ContinuousWithinAt]

