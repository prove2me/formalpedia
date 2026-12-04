-- Prove2me | solution 1 for Kyprianou.Ch07.pureJumpNoncreepingVigonCollapsedTailGapV1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T08:44:13.83078+00:00
-- url     : https://prove2.me/submissions/aa7d2bce-9187-42aa-9cf9-43bb42818228
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Theorems.hex_af.hex_14.Thm_Kyprianou_Ch07_pureJumpNoncreepingNormalizedCollapsedVigonBoundsV1
import Theorems.hex_57.hex_eb.Thm_Kyprianou_Ch07_twoPassVigonZeroDriftCollapsedGapV1
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hGaussianZero : sigma2 = 0)
    (hUnboundedVariation : ¬ ((∫⁻ x : ℝ in {x | |x| < 1},
      ENNReal.ofReal |x| ∂Pi) < ⊤))
    (hPositive : (∫⁻ t : ℝ in Ioc 0 1, ENNReal.ofReal t ∂Pi) = ⊤)
    (hNoCreep : ¬ (0 < Kyprianou.Ch05.creepingProbability P X (fun _ => (⊤ : WithTop NNReal)) 1)) :
    ∃ (c K : NNReal), 0 < c ∧ ∀ e : ℝ, 0 < e → e ≤ 1 →
      (c : ENNReal) ≤
        (∫⁻ t : ℝ in Ioc 0 e, ENNReal.ofReal (t^2) / (∫⁻ z : ℝ in Ico (-1) 0, ENNReal.ofReal ((-z) * min (-z) t) ∂Pi) ∂Pi) +
        ENNReal.ofReal e * ((∫⁻ t : ℝ in Ioc e 1, ENNReal.ofReal t ∂Pi) + (K : ENNReal)) / (∫⁻ z : ℝ in Ico (-1) 0, ENNReal.ofReal ((-z) * min (-z) e) ∂Pi) := by
  obtain ⟨c, C, K, hc, hC, hData⟩ :=
    Kyprianou.Ch07.pureJumpNoncreepingNormalizedCollapsedVigonBoundsV1 P X b sigma2 Pi
      hX hNonCompound hTriplet hGaussianZero hUnboundedVariation hPositive hNoCreep
  refine ⟨c / C, K, div_pos hc hC, ?_⟩
  intro e he he1
  obtain ⟨PiNeg, Aplus, Aminus, h⟩ := hData e he he1
  exact Kyprianou.Ch07.twoPassVigonZeroDriftCollapsedGapV1 Pi PiNeg Aplus Aminus c C K e he he1 hc hC h
