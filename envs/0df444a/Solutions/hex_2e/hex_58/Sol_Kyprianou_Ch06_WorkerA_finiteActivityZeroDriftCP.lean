-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.finiteActivityZeroDriftCP
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:55:47.311358+00:00
-- url     : https://prove2.me/submissions/757ca878-9722-4964-b678-b0ba54c09650

import Theorems.hex_4b.hex_8e.Thm_Kyprianou_Ch06_WorkerA_finiteActivityZeroMeasureCP
import Theorems.hex_d4.hex_41.Thm_Kyprianou_Ch06_WorkerA_finiteActivityPositiveMeasureCP
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (b : Real) (sigma2 : NNReal) (nu : Measure Real)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 nu)
    (hBV : (sigma2 = 0 ∧
      (∫⁻ x in Set.Ioo (-1 : Real) 1, ENNReal.ofReal |x| ∂nu) < ⊤))
    (hDrift : (b - ∫ x in Set.Ioo (-1 : Real) 1, x ∂nu) = 0)
    (hFinite : nu Set.univ < ⊤) :
    Kyprianou.Ch06.IsCompoundPoissonProcess P X := by
  by_cases hZ : nu = 0
  · exact WorkerA.finiteActivityZeroMeasureCP P X hX b sigma2 nu hTriplet hBV hDrift hFinite hZ
  · exact WorkerA.finiteActivityPositiveMeasureCP P X hX b sigma2 nu hTriplet hBV hDrift hFinite
      (pos_iff_ne_zero.mpr (fun h => hZ (Measure.measure_univ_eq_zero.mp h)))
