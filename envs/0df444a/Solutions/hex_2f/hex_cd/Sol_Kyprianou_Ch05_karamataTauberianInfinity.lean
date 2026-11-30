-- Prove2me | solution 1 for Kyprianou.Ch05.karamataTauberianInfinity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:22:52.588505+00:00
-- url     : https://prove2.me/submissions/57e27bd1-d450-452d-ad4e-ad6d12cbaf15

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Theorems.hex_96.hex_85.Thm_Kyprianou_Ch05_karamataInfinityForward
import Theorems.hex_36.hex_c6.Thm_Kyprianou_Ch05_karamataInfinityReverse
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch05 Set


/-- Theorem 5.13, printed p. 127: both directions of Karamata Tauberian equivalence. -/
theorem solution
    (U : Measure Real) (L : Real → Real) (rho : Real)
    (hL : SlowlyVaryingAtInfinity L)
    (hRho : 0 ≤ rho)
    (hSupport : U (Set.Iio (0 : Real)) = 0) :
    (Tendsto
       (fun theta : Real =>
         (positiveLaplace U theta).toReal /
           (theta ^ (-rho) * L (1 / theta)))
       (nhdsWithin (0 : Real) (Set.Ioi 0)) (nhds 1)) ↔
    (Tendsto
       (fun x : Real =>
         (cumulativePotential U x).toReal /
           (x ^ rho * L x / Real.Gamma (1 + rho)))
       atTop (nhds 1)) := by
  exact ⟨karamataInfinityForward U L rho hL hRho hSupport,
    karamataInfinityReverse U L rho hL hRho hSupport⟩
