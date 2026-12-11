-- Prove2me | solution 1 for QuantumAllostery.T05_model1A_steady_state_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:14:20.628103+00:00
-- url     : https://prove2.me/submissions/ce807326-20db-46a6-8cc5-e8c2b0efc068

theorem solution (c g2 gt Om : Int) :
    g2 * (4 * (Om * Om)) * (c + gt) =
    4 * (Om * Om) * ((4 * (Om * Om) + g2 * (c + gt)) - 4 * (Om * Om)) := by
  have h1 : 4 * (Om * Om) + g2 * (c + gt) - 4 * (Om * Om) = g2 * (c + gt) := by omega
  rw [h1]
  ac_rfl
