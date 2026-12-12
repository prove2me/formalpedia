-- Prove2me | solution 2 for CartanKillingDeligneQuantumRicci.an_nonlocal_sm_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:31:56.838745+00:00
-- url     : https://prove2.me/submissions/b744169b-eced-4844-bf89-88e5fc6da800

theorem solution (n : Int) :
    let V := n * (n + 1)
    let r := 2 * (n - 1)
    let smNum := n * n + n - 1
    let den := 2 * n * (n + 1) * (n - 1)
    r * smNum = (V - 1) * (2 * (n - 1)) ∧
    V * (r * smNum) = (V - 1) * den := by
  dsimp only
  constructor <;> grind
