-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC3.inversePositiveContactTail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:30:46.659849+00:00
-- url     : https://prove2.me/submissions/3e16d7e7-4d37-49ac-acb5-a48ce008ece5

import Theorems.hex_b2.hex_63.Thm_Kyprianou_Ch06_delayedInverseIsFirstStrictContact
import Theorems.hex_c5.hex_7f.Thm_Kyprianou_Ch06_WorkerC_continuousInverseRestart
import Mathlib.MeasureTheory.Measure.Support
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch06
set_option autoImplicit false

/-- Every finite continuous-clock inverse has strictly positive contact
occupation immediately to its right, whenever all interior contact windows do. -/
theorem solution {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (w : Omega) (mu : Measure NNReal)
    (hm : Monotone (fun t => L t w)) (hc : Continuous (fun t => L t w))
    (h0 : L 0 w = 0) (hs : HasLocalTimeSupportAtMaximum X L w)
    (hPos : ∀ a b : NNReal,
      (∃ t ∈ Ioo a b, t ∈ MaximumContactTimes X w) →
      0 < mu (MaximumContactTimes X w ∩ Ioo a b))
    (s : NNReal) (a : NNReal) (ha : inverseLocalTime L s w < (a : WithTop NNReal)) :
    0 < mu (MaximumContactTimes X w ∩ Ioo ((inverseLocalTime L s w).untopD 0) a) := by
  obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt ha)
  have hlev := (WorkerC.continuousInverseRestart L w hm hc h0 s u hu.symm).1
  have hInf := delayedInverseIsFirstStrictContact X L w u hm hs
  rw [hlev,← hu] at hInf
  have hContact : ∃ t ∈ Ioo u a, t ∈ MaximumContactTimes X w := by
    by_contra! hn
    have hle : (a : WithTop NNReal) ≤
        sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
          {t | u < t ∧ t ∈ MaximumContactTimes X w}) := by
      apply le_sInf
      rintro _ ⟨t,ht,rfl⟩
      exact WithTop.coe_le_coe.mpr (le_of_not_gt (fun hta => hn t ⟨ht.1,hta⟩ ht.2))
    rw [← hInf,hu] at hle
    exact (not_le_of_gt ha) hle
  rw [← hu,WithTop.untopD_coe]
  exact hPos u a hContact
