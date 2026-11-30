-- Prove2me | solution 1 for Kyprianou.Ch06.compoundPoissonOfBothExtremalOccupations
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:06:39.217728+00:00
-- url     : https://prove2.me/submissions/d0edca59-37fd-432d-aa5c-e68b9fc252ff

import Theorems.hex_c7.hex_13.Thm_Kyprianou_Ch06_WorkerA_openRegularityZeroOppositeExtremumOccupation
import Theorems.hex_81.hex_e8.Thm_Kyprianou_Ch06_WorkerA_bothOpenNotRegularImpliesClosedRegular
import Theorems.hex_63.hex_f6.Thm_Kyprianou_Ch06_onlyCompoundPoissonHasClosedNotOpenRegularity
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Data.ENNReal.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Defs
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hOccupations :
      P {omega |
        (∫⁻ t : NNReal,
          if X t omega = runningMaximum X t omega
          then (1 : ENNReal) else 0 ∂(Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real))))) > 0 ∧
        (∫⁻ t : NNReal,
          if X t omega =
            sInf ((fun u : NNReal => X u omega) '' Set.Icc 0 t)
          then (1 : ENNReal) else 0 ∂(Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real))))) > 0} = 1) :
    IsCompoundPoissonProcess P X := by
  obtain ⟨hmin,hmax⟩ := WorkerA.openRegularityZeroOppositeExtremumOccupation P X hX
  have hpos : ¬ IsRegularFor P X 0 (Set.Ioi 0) := by
    intro hr
    have hz := hmin hr
    have hnull : P {omega | ¬ ((∫⁻ t : NNReal, if X t omega = sInf ((fun u : NNReal => X u omega) '' Set.Icc 0 t) then (1 : ENNReal) else 0 ∂(Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real))))) = 0)} = 0 :=
      ae_iff.mp hz
    have hle := measure_mono (μ := P) (show
      {omega | 0 < (∫⁻ t : NNReal, if X t omega = Kyprianou.Ch06.runningMaximum X t omega then (1 : ENNReal) else 0 ∂(Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real))))) ∧ 0 < (∫⁻ t : NNReal, if X t omega = sInf ((fun u : NNReal => X u omega) '' Set.Icc 0 t) then (1 : ENNReal) else 0 ∂(Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real)))))} ⊆
      {omega | ¬ ((∫⁻ t : NNReal, if X t omega = sInf ((fun u : NNReal => X u omega) '' Set.Icc 0 t) then (1 : ENNReal) else 0 ∂(Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real))))) = 0)} from
      fun _ hw => ne_of_gt hw.2)
    rw [hnull] at hle
    rw [hOccupations] at hle
    exact (not_le_of_gt zero_lt_one) hle
  have hneg : ¬ IsRegularFor P X 0 (Set.Iio 0) := by
    intro hr
    have hz := hmax hr
    have hnull : P {omega | ¬ ((∫⁻ t : NNReal, if X t omega = Kyprianou.Ch06.runningMaximum X t omega then (1 : ENNReal) else 0 ∂(Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real))))) = 0)} = 0 :=
      ae_iff.mp hz
    have hle := measure_mono (μ := P) (show
      {omega | 0 < (∫⁻ t : NNReal, if X t omega = Kyprianou.Ch06.runningMaximum X t omega then (1 : ENNReal) else 0 ∂(Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real))))) ∧ 0 < (∫⁻ t : NNReal, if X t omega = sInf ((fun u : NNReal => X u omega) '' Set.Icc 0 t) then (1 : ENNReal) else 0 ∂(Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real)))))} ⊆
      {omega | ¬ ((∫⁻ t : NNReal, if X t omega = Kyprianou.Ch06.runningMaximum X t omega then (1 : ENNReal) else 0 ∂(Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real))))) = 0)} from
      fun _ hw => ne_of_gt hw.1)
    rw [hnull] at hle
    rw [hOccupations] at hle
    exact (not_le_of_gt zero_lt_one) hle
  exact onlyCompoundPoissonHasClosedNotOpenRegularity P X hX
    (WorkerA.bothOpenNotRegularImpliesClosedRegular P X hX hpos hneg) hpos
