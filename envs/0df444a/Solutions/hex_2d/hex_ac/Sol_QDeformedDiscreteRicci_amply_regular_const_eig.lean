-- Prove2me | solution 1 for QDeformedDiscreteRicci.amply_regular_const_eig
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:08:23.211261+00:00
-- url     : https://prove2.me/submissions/7e9737ba-8a23-4229-b039-629d21f4c3b9

theorem solution (k a1 b1 : Int) (hb : b1 = k - 1 - a1) :
    (2 * k + a1) - 4 * a1 + 2 * k - 4 * b1 = 4 + a1 := by
  omega
