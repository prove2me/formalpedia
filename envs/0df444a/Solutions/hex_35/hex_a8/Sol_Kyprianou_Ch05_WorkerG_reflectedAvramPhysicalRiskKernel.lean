-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerG.reflectedAvramPhysicalRiskKernel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:50:48.756716+00:00
-- url     : https://prove2.me/submissions/72abe34a-e352-4c93-9fc9-d45bcc8dde2f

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
import Theorems.hex_6d.hex_49.Thm_Kyprianou_Ch04_exercise42AvramIsLevyProcessV1
import Theorems.hex_ca.hex_4d.Thm_Kyprianou_Ch05_exercise52IntegratedTailProbabilityV1
import Theorems.hex_42.hex_14.Thm_Kyprianou_Ch05_exercise52IntegratedTailSupportV1
import Theorems.hex_ac.hex_d7.Thm_Kyprianou_Ch05_WorkerG_physicalRiskKernelOfFirstRecord
import Theorems.hex_ae.hex_1e.Thm_Kyprianou_Ch05_WorkerG_reflectedFirstRecordLaw

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal
set_option autoImplicit false
open MeasureTheory Set Filter
open Set MeasureTheory
open scoped NNReal ENNReal
open scoped ENNReal NNReal Topology
open MeasureTheory Set Function Filter ProbabilityTheory
open MeasureTheory Set Filter AvramDividend.Classical
open Kyprianou.Ch05
open MeasureTheory Set Filter ProbabilityTheory Function AvramDividend.Classical
open scoped NNReal ENNReal Topology

theorem solution
    {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Filtration NNReal mΩ} (L : SpectrallyNegativeLevy P G)
    (hBV : L.BoundedVariation) (hd : 0 < L.drift)
    (hmean : 0 < derivWithin L.ψ (Ici 0) 0)
    (nu : Measure ℝ) (m : ℝ) (hm : 0 < m) (hnet : m < L.drift)
    (hnu : L.ν = nu.map (fun z => -z))
    (hfin : ∀ z > 0, nu (Ioi z) ≠ ⊤)
    (hM : m = ∫ z in Ioi (0 : ℝ), (nu (Ioi z)).toReal ∂volume)
    (x : ℝ) (hx : 0 < x) (A B : Set ℝ) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    let Y : NNReal → Ω → ℝ := fun t w => -L.X t w
    let F := ascendingRecordJumpDistribution nu m
    let r := ENNReal.ofReal (m/L.drift)
    P {w | PassageFinite Y (fun _ => ⊤) x w ∧
      passageOvershoot Y (fun _ => ⊤) x w ∈ A ∧
      x - runningSupremumBefore Y (passageFiniteTime Y (fun _ => ⊤) x w) w ∈ B} =
    r * renewalJointKernel
      (Measure.sum (fun n : ℕ => r^n • renewalConvolutionPower F n)) F x A B := by
  let F := ascendingRecordJumpDistribution nu m
  let r := ENNReal.ofReal (m/L.drift)
  let : IsProbabilityMeasure F := Kyprianou.Ch05.exercise52IntegratedTailProbabilityV1 nu m hm hM
  have hFpos : F (Iic 0) = 0 :=
    (Kyprianou.Ch05.exercise52IntegratedTailSupportV1 nu m ‹IsProbabilityMeasure F›).1
  have hr : r < 1 := by
    simpa [r] using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 ((div_lt_one hd).2 hnet)
  have hL := Kyprianou.Ch04.exercise42AvramIsLevyProcessV1 P G L
  have hme (t : NNReal) : Measurable (L.X t) := (L.adapted t).mono (G.le t) le_rfl
  have hc (w : Ω) (t : NNReal) : IsCadlagAt (fun t => L.X t w) t := by
    refine ⟨L.rightCont w t,?_⟩
    by_cases ht : 0 < t
    · exact L.leftLim w t ht
    · have h0 : t = 0 := le_antisymm (le_of_not_gt ht) zero_le
      subst t
      exact ⟨0,by simp⟩
  let τ : Ω → WithTop NNReal := fun w =>
    Kyprianou.Ch03.firstHittingTime L.X (Iio 0) w
  let f : Ω → NNReal := fun w => (τ w).untopD 0
  have he (w : Ω) (hw : τ w ≠ ⊤) : τ w = (f w : WithTop NNReal) := by
    change τ w = ↑((τ w).untopD 0)
    cases h : τ w with
    | top => exact (hw h).elim
    | coe t => rfl
  have h := Kyprianou.Ch05.WorkerG.reflectedFirstRecordLaw L hBV hd hmean nu m hm hnu hfin f he
  have hclock (w : Ω) : τ w = sInf {v : WithTop NNReal | ∃ t : NNReal,
      v = ↑t ∧ 0 < t ∧ L.X t w < 0} := by
    unfold τ Kyprianou.Ch03.firstHittingTime
    congr 1
    ext v
    constructor
    · rintro ⟨t,⟨ht,hval⟩,rfl⟩
      exact ⟨t,rfl,ht,hval⟩
    · rintro ⟨t,rfl,ht,hval⟩
      exact ⟨t,⟨ht,hval⟩,rfl⟩
  have hFirst : (P.restrict {w | (sInf {v : WithTop NNReal | ∃ t : NNReal,
      v = ↑t ∧ 0 < t ∧ L.X t w < 0}) ≠ ⊤}).map
      (fun w => -L.X ((sInf {v : WithTop NNReal | ∃ t : NNReal,
        v = ↑t ∧ 0 < t ∧ L.X t w < 0}).untopD 0) w) = r • F := by
    change (P.restrict {w | τ w ≠ ⊤}).map (fun w => -L.X (f w) w) = _ at h
    simpa only [f,hclock] using h
  exact Kyprianou.Ch05.WorkerG.physicalRiskKernelOfFirstRecord P L.X hL hme hc F hFpos r hr hFirst x hx A B hA hB
