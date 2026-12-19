-- Prove2me | solution 1 for InterviewSched.corollary_39_3
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:51:13.352943+00:00
-- url     : https://prove2.me/submissions/dd717ef1-5c3a-46b9-b181-ae9389433ff4

import Mathlib
import Definitions.hex_1b.hex_cc.Def_InterviewSched_Algorithm2

open Classical MeasureTheory InterviewSched
open scoped ENNReal

theorem solution {n m : ℕ} (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (hnm : n ≤ m)
    (sel : Selector n m) (hsel : IsMaxMatchingSelector sel) (ω : ValueTable n m) (hgood : ¬ Alg2KBad I ω sel (alg2K n m)) :
    ¬ (alg2 I ω sel).ReachedPhase3 := by
  intro h
  unfold Alg2KBad IsKBad at hgood
  obtain ⟨_, t, ht, _⟩ := not_not.mp hgood
  unfold Alg2Run.ReachedPhase3 at h
  simp [Alg2Run.t0, h] at ht
