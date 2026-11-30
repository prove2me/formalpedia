-- Prove2me | solution 1 for Kyprianou.Ch05.karamataZeroForwardFinite
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:26:58.028324+00:00
-- url     : https://prove2.me/submissions/a1144b2f-6013-4cc6-9690-58567d349c30

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_68.hex_8e.Def_Kyprianou_Ch05_MonotoneDensity
import Theorems.hex_f3.hex_97.Thm_Kyprianou_Ch05_karamataForwardFilter
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05
theorem solution
    (U : Measure Real) (L : Real → Real) (rho : Real)
    (hL : SlowlyVaryingAtZero L) (hRho : 0 ≤ rho)
    (hSupport : U (Iio 0) = 0)
    (hFinite : ∀ t : Real, 0 < t → positiveLaplace U t ≠ ⊤) :
    Tendsto (fun theta : Real => (positiveLaplace U theta).toReal / (theta ^ (-rho) * L (1 / theta))) atTop (nhds 1) →
    Tendsto (fun x : Real => (cumulativePotential U x).toReal / (x ^ rho * L x / Real.Gamma (1 + rho))) (nhdsWithin (0 : Real) (Ioi 0)) (nhds 1) := by
  intro h
  apply karamataForwardFilter U L rho (nhdsWithin (0 : Real) (Ioi 0)) atTop hRho hSupport hFinite
    self_mem_nhdsWithin hL.1
  · intro t ht
    simpa only [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero.const_mul_atTop ht)
  · intro t ht
    simpa using hL.2 t ht
  · exact h
