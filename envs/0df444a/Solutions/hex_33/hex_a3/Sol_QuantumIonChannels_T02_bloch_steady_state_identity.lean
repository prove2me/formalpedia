-- Prove2me | solution 1 for QuantumIonChannels.T02_bloch_steady_state_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:14:40.524334+00:00
-- url     : https://prove2.me/submissions/b4b765e5-44e3-4a2d-a9d7-ec59fa5f1705

theorem solution (A y V : Int) :
    let W2 := A * A + A * y
    (W2 + V * V) - (A * A + V * V) = A * y := by
  intro W2
  dsimp only [W2]
  omega
