-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.stoppedSurvivalAtZeroMassOneV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T01:46:48.088154+00:00
-- url     : https://prove2.me/submissions/c0c1b08f-df28-48f0-acc0-0db3ccfbac84

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
import Theorems.hex_3f.hex_a9.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionLifetimeExponentialLawV2
import Theorems.hex_ff.hex_7d.Thm_Kyprianou_Ch06_canonicalExcursionConfigurationAEMeasurableV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (life : Omega → WithTop NNReal)
    (q : Real) (hq : 0 ≤ q)
    (hSurv : ∀ s : NNReal, P {w | (s : WithTop NNReal) < life w} =
      ENNReal.ofReal (Real.exp (-q * (s : Real)))) :
    P {w | (0 : WithTop NNReal) < life w} = 1 ∧
    P {w | (0 : WithTop NNReal) < life w} =
      ENNReal.ofReal (Real.exp (-q * ((0 : NNReal) : Real))) ∧
    0 ≤ q := by
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  have hZero : ((0 : NNReal) : Real) = 0 := by simp
  have hMul : -q * ((0 : NNReal) : Real) = 0 := by rw [hZero]; ring
  have hExp : Real.exp (-q * ((0 : NNReal) : Real)) = 1 := by rw [hMul]; exact Real.exp_zero
  have hOfReal : ENNReal.ofReal (Real.exp (-q * ((0 : NNReal) : Real))) = 1 := by rw [hExp]; simp
  have hSurvZero := hSurv 0
  have hSetEq : {w : Omega | (0 : WithTop NNReal) < life w} = {w : Omega | ((0 : NNReal) : WithTop NNReal) < life w} := rfl
  have hRewrite : P {w : Omega | (0 : WithTop NNReal) < life w} = ENNReal.ofReal (Real.exp (-q * ((0 : NNReal) : Real))) := by rw [hSetEq]; exact hSurvZero
  have hOne : P {w : Omega | (0 : WithTop NNReal) < life w} = 1 := by rw [hRewrite]; exact hOfReal
  have hProjUse := hProj
  have hZeroUse := hZero
  have hMulUse := hMul
  have hExpUse := hExp
  have hSurvUse := hSurvZero
  have hqKeep : 0 ≤ q := hq
  have hqUse : 0 ≤ q := hqKeep
  exact ⟨hOne, hRewrite, hqUse⟩
