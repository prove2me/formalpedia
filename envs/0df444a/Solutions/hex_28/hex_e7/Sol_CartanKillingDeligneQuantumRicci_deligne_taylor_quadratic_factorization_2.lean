-- Prove2me | solution 2 for CartanKillingDeligneQuantumRicci.deligne_taylor_quadratic_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:31:21.923888+00:00
-- url     : https://prove2.me/submissions/3e727c69-ecc0-4deb-a730-d2bafcf1454b

theorem solution (hv x : Int) :
    let T := hv - 3
    let a1_3 := 2 * (hv - 6)
    3 * x * x - (2 * a1_3 + 3 - 3 * T) * x - 3 * T
      = (3 * x - T) * (x + 3) := by
  dsimp only
  grind
