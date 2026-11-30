-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerG.liveRecordCrossingCellsDisjoint
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:49:38.376316+00:00
-- url     : https://prove2.me/submissions/5f64430c-a019-4dfa-81e6-93e0fdbd2a2f

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.AEDisjoint
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_c0.hex_c9.Def_Kyprianou_Ch05_RenewalEpochProcess
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_42.hex_f5.Def_Kyprianou_Ch05_RiskConditionalPassage
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal
set_option autoImplicit false
open MeasureTheory Set Filter
open Set MeasureTheory
open scoped NNReal ENNReal
open scoped ENNReal NNReal Topology
open Kyprianou.Ch05

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (D : ℕ → Set Ω) (S J : ℕ → Ω → ℝ)
    (hmD : ∀ n, MeasurableSet (D n))
    (hMono : ∀ᵐ w ∂P, Monotone (fun n => S n w))
    (hAdd : ∀ n, S (n+1) =ᵐ[P.restrict (D (n+1))]
      fun w => S n w + J n w)
    (x : ℝ) (A B : Set ℝ) (hApos : A ⊆ Ioi 0) :
    Pairwise (AEDisjoint P on (fun n : ℕ =>
      ({w | S n w ∈ Icc 0 x ∧ J n w-(x-S n w) ∈ A ∧
        x-S n w ∈ B} ∩ D (n+1)))) := by
  let C (n : ℕ) : Set Ω := {w | S n w ∈ Icc 0 x ∧
    J n w-(x-S n w) ∈ A ∧ x-S n w ∈ B} ∩ D (n+1)
  have hA (n : ℕ) : ∀ᵐ w ∂P, w ∈ D (n+1) →
      S (n+1) w = S n w + J n w :=
    (ae_restrict_iff' (hmD (n+1))).mp (hAdd n)
  have hlt (n m : ℕ) (hnm : n < m) : AEDisjoint P (C n) (C m) := by
    have he : ∀ᵐ w ∂P, w ∉ C n ∩ C m := by
      filter_upwards [hMono, hA n] with w hw ha
      intro hwc
      have h₁ := hApos hwc.1.1.2.1
      have h₂ := hwc.2.1.1.2
      have heq := ha hwc.1.2
      have hm := hw (show n+1 ≤ m by omega)
      change 0 < J n w - (x-S n w) at h₁
      change S (n+1) w ≤ S m w at hm
      linarith
    simpa [ae_iff, AEDisjoint] using he
  intro n m hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hlt n m h
  · exact (hlt m n h).symm
