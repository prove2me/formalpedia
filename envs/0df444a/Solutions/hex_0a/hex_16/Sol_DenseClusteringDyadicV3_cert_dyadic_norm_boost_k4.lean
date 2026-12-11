-- Prove2me | solution 1 for DenseClusteringDyadicV3.cert_dyadic_norm_boost_k4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:52:08.073472+00:00
-- url     : https://prove2.me/submissions/ec52a01e-85e5-419b-b776-3a8916e5f2ca

import Definitions.hex_b2.hex_f4.Def_DenseClusteringDyadicV3_8JPSDE

open DenseClusteringDyadicV3 DenseClusteringDyadicV3.Mat2

theorem solution :
    ((2 * 3 ^ 15 : Int) ^ 16 = (3 ^ 16 : Int) ^ 15 * (2 ^ 16 : Int)) := by
  decide
