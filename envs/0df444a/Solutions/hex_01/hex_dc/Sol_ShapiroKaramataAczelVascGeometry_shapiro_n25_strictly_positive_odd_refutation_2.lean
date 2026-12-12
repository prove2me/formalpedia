-- Prove2me | solution 2 for ShapiroKaramataAczelVascGeometry.shapiro_n25_strictly_positive_odd_refutation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:16:28.147559+00:00
-- url     : https://prove2.me/submissions/e7baeb11-59ad-4488-a486-310a3d4db35e

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry

theorem solution :
    shapiroWitness25.length = 25 ∧
    shapiroWitness25.all (fun x => decide (0 < x)) = true ∧
    0 < (shapiroSumExact shapiroWitness25).2 ∧
    2 * (shapiroSumExact shapiroWitness25).1 < 25 * (shapiroSumExact shapiroWitness25).2 := by
  decide
