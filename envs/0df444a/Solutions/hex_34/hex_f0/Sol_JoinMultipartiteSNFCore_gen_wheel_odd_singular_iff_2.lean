-- Prove2me | solution 2 for JoinMultipartiteSNFCore.gen_wheel_odd_singular_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:17:52.828347+00:00
-- url     : https://prove2.me/submissions/cda9f0c7-7752-4951-85ee-5295059b7339

theorem solution (a r : Nat) (ha : a ≥ 2) (hr : r ≥ 1) :
    (a - 2) * (2 * r + 1) = 4 * (a - 1) ↔ (a = 6 ∧ r = 2) := by
  constructor
  · intro heq
    have hr2 : r ≥ 2 := by
      cases r with
      | zero => omega
      | succ r1 =>
        cases r1 with
        | zero => simp at heq; omega
        | succ _ => omega
    have hfac : (a - 2) * (2 * r - 3) = 4 := by
      have hsplit : 2 * r + 1 = (2 * r - 3) + 4 := by omega
      rw [hsplit, Nat.mul_add] at heq
      omega
    have hle : 2 * r - 3 ≤ 4 := by
      cases ha_eq : a - 2 with
      | zero => rw [ha_eq, Nat.zero_mul] at hfac; omega
      | succ k =>
        have : 2 * r - 3 ≤ (k + 1) * (2 * r - 3) := Nat.le_mul_of_pos_left (2 * r - 3) (by omega)
        rw [← ha_eq, hfac] at this
        exact this
    have hval : 2 * r - 3 = 1 ∨ 2 * r - 3 = 3 := by omega
    rcases hval with h1 | h3
    · rw [h1, Nat.mul_one] at hfac
      exact ⟨by omega, by omega⟩
    · rw [h3] at hfac
      omega
  · rintro ⟨rfl, rfl⟩
    decide
