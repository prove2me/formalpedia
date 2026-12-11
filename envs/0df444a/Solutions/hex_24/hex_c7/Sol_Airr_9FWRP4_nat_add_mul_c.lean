-- Prove2me | solution 1 for Airr_9FWRP4.nat_add_mul_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:26:23.832773+00:00
-- url     : https://prove2.me/submissions/0f043105-e7cd-4e10-a39d-614f4dd226cd

theorem solution (a b c : Nat) : (a + b) * c = a * c + b * c := by
  have h1 : (a + b) * c = c * (a + b) := Nat.mul_comm (a + b) c
  have h2 : c * (a + b) = c * a + c * b := Nat.mul_add c a b
  have h3 : c * a = a * c := Nat.mul_comm c a
  have h4 : c * b = b * c := Nat.mul_comm c b
  exact Eq.trans h1 (Eq.trans h2 (h3 ▸ h4 ▸ rfl))
