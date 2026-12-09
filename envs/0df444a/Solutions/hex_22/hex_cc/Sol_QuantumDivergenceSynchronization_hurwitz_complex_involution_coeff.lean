-- Prove2me | solution 1 for QuantumDivergenceSynchronization.hurwitz_complex_involution_coeff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:43:10.662692+00:00
-- url     : https://prove2.me/submissions/3fefdcf8-db34-492f-b049-83c90b898ceb

theorem solution (z0 z1 : Int) :
    z0 + (-z0) = 0 ∧ z1 + (-z1) = 0 :=
  ⟨by omega, by omega⟩
