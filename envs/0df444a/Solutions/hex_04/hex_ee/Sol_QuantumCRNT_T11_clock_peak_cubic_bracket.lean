-- Prove2me | solution 1 for QuantumCRNT.T11_clock_peak_cubic_bracket
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:36:31.72223+00:00
-- url     : https://prove2.me/submissions/3f739aaa-5ccf-45a7-98fa-7a91be2acd2b

theorem solution :
    (1931 * 1931 * 1931 + 1000 * 1931 * 1931 - 1000000 * 1931 - 9000000000 : Int) < 0 ∧
    (0 : Int) < (1932 * 1932 * 1932 + 1000 * 1932 * 1932 - 1000000 * 1932 - 9000000000 : Int) :=
  ⟨by omega, by omega⟩
