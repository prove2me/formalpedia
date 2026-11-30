-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.normalisationObservables
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:44:55.287816+00:00
-- url     : https://prove2.me/submissions/dd69bd2d-798e-416d-b35a-2c8ef6503eb8

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_a5.hex_44.Thm_Kyprianou_Ch06_realLevyComponentsToPublished
import Theorems.hex_06.hex_f9.Thm_Kyprianou_Ch06_zeroTimeNormalisationAeEq
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- All Chapter 6 entrance, running maximum, drawdown and contact observables are invariant on the single full-probability normalisation event. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : NNReal → Ω → ℝ) (h : Kyprianou.Ch06.IsRealLevyProcess P X) :
    let Y : NNReal → Ω → ℝ := fun t w => if t = 0 then 0 else X t w
    ∀ᵐ w ∂P, (∀ x B, Kyprianou.Ch06.firstEntranceTime Y x B w =
      Kyprianou.Ch06.firstEntranceTime X x B w) ∧
      (∀ t, Kyprianou.Ch06.runningMaximum Y t w = Kyprianou.Ch06.runningMaximum X t w) ∧
      (∀ t, Kyprianou.Ch06.drawdown Y t w = Kyprianou.Ch06.drawdown X t w) ∧
      Kyprianou.Ch06.MaximumContactTimes Y w = Kyprianou.Ch06.MaximumContactTimes X w := by
  dsimp only
  filter_upwards [Kyprianou.Ch06.zeroTimeNormalisationAeEq P X h.2.1] with w hw
  have he : (fun t : NNReal => if t = 0 then 0 else X t w) = fun t => X t w := funext hw
  have hmax (t : NNReal) :
      Kyprianou.Ch06.runningMaximum (fun t w => if t = 0 then 0 else X t w) t w =
      Kyprianou.Ch06.runningMaximum X t w := by
    unfold Kyprianou.Ch06.runningMaximum
    rw [he]
  refine ⟨?_,hmax,?_,?_⟩
  · intro x B
    unfold Kyprianou.Ch06.firstEntranceTime
    simp only [hw]
  · intro t
    unfold Kyprianou.Ch06.drawdown
    rw [hmax]
    exact congrArg (fun z => Kyprianou.Ch06.runningMaximum X t w - z) (hw t)
  · ext t
    unfold Kyprianou.Ch06.MaximumContactTimes
    simp only [mem_ofPred_eq,hw,hmax]
