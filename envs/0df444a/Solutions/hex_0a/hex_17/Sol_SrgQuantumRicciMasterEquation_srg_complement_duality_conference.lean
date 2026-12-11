-- Prove2me | solution 1 for SrgQuantumRicciMasterEquation.srg_complement_duality_conference
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T19:58:22.766453+00:00
-- url     : https://prove2.me/submissions/0e7cdd71-281d-4440-8daf-bc438a886909

import Mathlib
theorem solution (t : Int) :
    let v := 4 * t + 1
    let k := 2 * t
    let lam := t - 1
    let mu := t
    v - k - 1 = k ∧
    v - 2 * k + mu - 2 = lam ∧
    v - 2 * k + lam = mu := by
  intro v k lam mu
  simp only [v, k, lam, mu]
  refine ⟨?_, ?_, ?_⟩ <;> ring
