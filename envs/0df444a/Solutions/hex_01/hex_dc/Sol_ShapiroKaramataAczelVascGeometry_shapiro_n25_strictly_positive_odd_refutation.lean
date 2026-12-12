-- Prove2me | solution 1 for ShapiroKaramataAczelVascGeometry.shapiro_n25_strictly_positive_odd_refutation
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:13:09.146087+00:00
-- url     : https://prove2.me/submissions/dfe588db-e955-4bf9-89e7-73bddd07e525

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry
theorem solution :
    shapiroWitness25.length = 25 ∧
    shapiroWitness25.all (fun x => decide (0 < x)) = true ∧
    0 < (shapiroSumExact shapiroWitness25).2 ∧
    2 * (shapiroSumExact shapiroWitness25).1 < 25 * (shapiroSumExact shapiroWitness25).2 := by
  decide +kernel
