-- Prove2me | solution 1 for FrontierF132.unified_grand_hybrid_det
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:00:38.589433+00:00
-- url     : https://prove2.me/submissions/a4b3c1ba-4922-4998-b92f-ef00ccf3420b

theorem solution :
    let qprod : Nat := 2 ^ 10 * 5 * 4 * 6
    let term_2 : Nat := 10 * (2 ^ 9 * 5 * 4 * 6)
    let term_c5 : Nat := 6 * (2 ^ 10 * 4 * 6)
    let term_k4 : Nat := 3 * (2 ^ 10 * 5 * 6)
    let term_k6 : Nat := 5 * (2 ^ 10 * 5 * 4)
    let delta := term_2 + term_c5 + term_k4 + term_k6
    qprod = 122880 ∧ delta = 956416 ∧ (2 ^ 10 * 934 : Nat) = 956416 := by
  decide
