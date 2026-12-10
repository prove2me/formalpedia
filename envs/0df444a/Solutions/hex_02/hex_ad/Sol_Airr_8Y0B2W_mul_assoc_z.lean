-- Prove2me | solution 1 for Airr_8Y0B2W.mul_assoc_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:24:42.383547+00:00
-- url     : https://prove2.me/submissions/b468808b-bf09-49b5-904e-23424e7ca76e

theorem solution (a b : Nat) : ∀ c : Nat, (a * b) * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
    change (a * b) * c + a * b = a * (b * c + b)
    rw [Nat.mul_add, solution a b c]
