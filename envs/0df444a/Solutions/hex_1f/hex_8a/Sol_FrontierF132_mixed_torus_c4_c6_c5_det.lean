-- Prove2me | solution 1 for FrontierF132.mixed_torus_c4_c6_c5_det
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:00:04.792312+00:00
-- url     : https://prove2.me/submissions/8ee5e93d-2cb5-415c-b0d3-36aaa6704d1c

theorem solution :
    let delta : Nat := 5 * (1 * 16 * 5) + 6 * 32
    delta = 592 ∧ (1 ^ 6 * 2 ^ 3 * 74 : Nat) = 592 := by
  decide
