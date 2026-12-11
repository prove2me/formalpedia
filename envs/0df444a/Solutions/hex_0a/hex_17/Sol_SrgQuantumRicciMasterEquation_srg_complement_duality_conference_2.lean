-- Prove2me | solution 2 for SrgQuantumRicciMasterEquation.srg_complement_duality_conference
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:58:53.426834+00:00
-- url     : https://prove2.me/submissions/a0886e6d-1b15-427f-98d9-d4c09aa35ea6

theorem solution (t : Int) :
    let v := 4 * t + 1
    let k := 2 * t
    let lam := t - 1
    let mu := t
    v - k - 1 = k ∧
    v - 2 * k + mu - 2 = lam ∧
    v - 2 * k + lam = mu := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> omega
