-- Prove2me | solution 1 for JoinMultipartiteSNFCore.gen_wheel_odd_singular_iff
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T03:15:58.22457+00:00
-- url     : https://prove2.me/submissions/84e78e8f-170f-4aaf-93cc-6ffdbb5aeefc


theorem solution (a r : Nat) (ha : a ≥ 2) (hr : r ≥ 1) :
    (a - 2) * (2 * r + 1) = 4 * (a - 1) ↔ (a = 6 ∧ r = 2) := by
  constructor
  · intro h
    match r, hr, h with
    | 1, _, h => simp at h; omega
    | 2, _, h => simp at h; omega
    | 3, _, h => simp at h; omega
    | r+4, _, h =>
      have h1 : (a - 2) * 9 ≤ (a - 2) * (2 * (r + 4) + 1) := Nat.mul_le_mul_left _ (by omega)
      rw [h] at h1
      have h2 : a - 2 = 0 := by omega
      rw [h2, Nat.zero_mul] at h
      omega
  · rintro ⟨rfl, rfl⟩; decide
#print axioms solution
