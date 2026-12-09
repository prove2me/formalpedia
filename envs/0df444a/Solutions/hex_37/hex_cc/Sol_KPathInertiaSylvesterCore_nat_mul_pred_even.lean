-- Prove2me | solution 1 for KPathInertiaSylvesterCore.nat_mul_pred_even
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:23:18.999671+00:00
-- url     : https://prove2.me/submissions/d32df5b4-47c0-432a-9f0e-943896e72bb7

theorem solution (m : Nat) : ∃ r : Nat, m * (m - 1) = 2 * r := by
  induction m with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    cases n with
    | zero => exact ⟨0, rfl⟩
    | succ p =>
      rcases ih with ⟨r, hr⟩
      refine ⟨r + p + 1, ?_⟩
      have h1 : (p + 2) * (p + 1) = (p + 1) * p + 2 * (p + 1) := by
        calc
          (p + 2) * (p + 1) = (p + 1) * (p + 2) := Nat.mul_comm _ _
          _ = (p + 1) * p + (p + 1) * 2 := Nat.mul_add (p + 1) p 2
          _ = (p + 1) * p + 2 * (p + 1) := by rw [Nat.mul_comm (p + 1) 2]
      have h2 : (p + 1) * (p + 1 - 1) = (p + 1) * p := rfl
      rw [h2] at hr
      change (p + 2) * (p + 1) = 2 * (r + p + 1)
      omega
