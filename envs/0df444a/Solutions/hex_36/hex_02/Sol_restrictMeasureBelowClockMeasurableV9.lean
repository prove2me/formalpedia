-- Prove2me | solution 1 for restrictMeasureBelowClockMeasurableV9
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-16T11:38:49.502953+00:00
-- url     : https://prove2.me/submissions/088e029b-2ddf-48d3-afa7-a0385769f748

import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Measure.Prod
set_option autoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal

theorem solution {E : Type} [MeasurableSpace E]
    (clock : E → NNReal) (hClock : Measurable clock)
    (v : Nat → NNReal)
    (hDense : ∀ a : NNReal, ∀ l : WithTop NNReal, (a : WithTop NNReal) < l →
      ∃ k : Nat, a ≤ v k ∧ (v k : WithTop NNReal) < l) :
    Measurable (fun z : Measure E × WithTop NNReal =>
      z.1.restrict {a | (clock a : WithTop NNReal) < z.2}) := by

  classical
  apply Measure.measurable_of_measurable_coe
  intro s hs
  let A (k : ℕ) := s ∩ {a | clock a ≤ v k}
  let F (l : WithTop NNReal) (k : ℕ) := if (v k : WithTop NNReal) < l then A k else ∅
  have hA (k : ℕ) : MeasurableSet (A k) :=
    hs.inter (measurableSet_le hClock measurable_const)
  have hf (k : ℕ) :
      Measurable fun z : Measure E × WithTop NNReal => z.1 (F z.2 k) := by
    have hp : MeasurableSet {z : Measure E × WithTop NNReal | (v k : WithTop NNReal) < z.2} :=
      measurableSet_lt measurable_const measurable_snd
    have hm : Measurable (fun z : Measure E × WithTop NNReal => z.1 (A k)) :=
      (Measure.measurable_coe (hA k)).comp measurable_fst
    simpa only [F, apply_ite, measure_empty] using
      (hm.ite hp (measurable_const (a := (0 : ℝ≥0∞))))
  have hmono {j k : ℕ} (hle : v j ≤ v k) : A j ⊆ A k :=
    fun _ ha => ⟨ha.1, le_trans ha.2 hle⟩
  have hd (l : WithTop NNReal) : Directed (· ⊆ ·) (F l) := by
    intro j k
    by_cases hj : (v j : WithTop NNReal) < l
    · by_cases hk : (v k : WithTop NNReal) < l
      · rcases le_total (v j) (v k) with h | h
        · exact ⟨k, by simpa only [F, if_pos hj, if_pos hk] using hmono h, Subset.rfl⟩
        · exact ⟨j, Subset.rfl, by simpa only [F, if_pos hj, if_pos hk] using hmono h⟩
      · exact ⟨j, Subset.rfl, by rw [show F l k = ∅ from if_neg hk]; exact empty_subset _⟩
    · exact ⟨k, by rw [show F l j = ∅ from if_neg hj]; exact empty_subset _, Subset.rfl⟩
  have hu (l : WithTop NNReal) :
      s ∩ {a | (clock a : WithTop NNReal) < l} = ⋃ k, F l k := by
    ext a
    constructor
    · intro ha
      obtain ⟨k, hle, hlt⟩ := hDense (clock a) l ha.2
      exact mem_iUnion.mpr ⟨k, by rw [show F l k = A k from if_pos hlt]; exact ⟨ha.1, hle⟩⟩
    · intro ha
      obtain ⟨k, hk⟩ := mem_iUnion.mp ha
      by_cases hlt : (v k : WithTop NNReal) < l
      · rw [show F l k = A k from if_pos hlt] at hk
        exact ⟨hk.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hk.2) hlt⟩
      · rw [show F l k = ∅ from if_neg hlt] at hk
        exact False.elim hk
  have he : (fun z : Measure E × WithTop NNReal =>
      (z.1.restrict {a | (clock a : WithTop NNReal) < z.2}) s) =
      fun z => ⨆ k, z.1 (F z.2 k) := by
    funext z
    rw [Measure.restrict_apply hs, hu, (hd z.2).measure_iUnion]
  rw [he]
  exact .iSup hf
