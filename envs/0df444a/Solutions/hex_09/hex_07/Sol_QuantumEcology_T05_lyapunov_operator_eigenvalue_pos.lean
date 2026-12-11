-- Prove2me | solution 1 for QuantumEcology.T05_lyapunov_operator_eigenvalue_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:14:09.782219+00:00
-- url     : https://prove2.me/submissions/3b32cc12-94f1-4f72-a607-aa42b56d944f

theorem solution (la lb : Int) (ha : la > 0) (hb : lb > 0) :
    la + lb > 0 := by
  omega
