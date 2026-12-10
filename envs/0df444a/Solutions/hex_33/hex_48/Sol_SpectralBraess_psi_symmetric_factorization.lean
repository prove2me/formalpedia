-- Prove2me | solution 1 for SpectralBraess.psi_symmetric_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:05:56.089507+00:00
-- url     : https://prove2.me/submissions/ed946278-5124-4fce-8198-94e50c83ad1c

theorem solution (r lam theta : Int) :
    (lam * r + 1 - theta * (r + 1)) * (lam * r + 1 - theta * (r + 1)) - 1 =
    (lam * r - theta * (r + 1)) * (lam * r + 2 - theta * (r + 1)) := by
  let X := lam * r - theta * (r + 1)
  have h1 : lam * r + 1 - theta * (r + 1) = X + 1 := by omega
  have h2 : lam * r + 2 - theta * (r + 1) = X + 2 := by omega
  rw [h1, h2]
  change (X + 1) * (X + 1) - 1 = X * (X + 2)
  simp only [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul]
  omega
