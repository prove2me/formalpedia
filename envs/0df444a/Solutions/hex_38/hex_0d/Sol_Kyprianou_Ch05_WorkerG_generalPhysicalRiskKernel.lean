-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerG.generalPhysicalRiskKernel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T16:01:51.120158+00:00
-- url     : https://prove2.me/submissions/27275830-5bdc-43b3-bc08-ee1414f80ea1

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
import Theorems.hex_d5.hex_05.Thm_Kyprianou_Ch03_levyProcessCompletionTransportV1
import Theorems.hex_aa.hex_47.Thm_Kyprianou_Ch04_exercise49AllPathCadlagVersionV1
import Theorems.hex_35.hex_a8.Thm_Kyprianou_Ch05_WorkerG_reflectedAvramPhysicalRiskKernel
import Theorems.hex_d5.hex_b6.Thm_Kyprianou_Ch05_WorkerG_negateLeanLevyProcess
import Theorems.hex_e4.hex_70.Thm_Kyprianou_Ch05_WorkerG_reflectLevyMeasure
import Theorems.hex_57.hex_2a.Thm_Kyprianou_Ch05_WorkerG_reflectedProcessLK
import Theorems.hex_ca.hex_53.Thm_WorkerG_reflectedMeanDerivative
import Theorems.hex_a6.hex_d7.Thm_Kyprianou_Ch05_WorkerG_exactNegativeModel
import Theorems.hex_59.hex_f2.Thm_Kyprianou_Ch05_WorkerG_completionMapEq
import Theorems.hex_9d.hex_ac.Thm_Kyprianou_Ch05_WorkerG_reflectedBVDrift

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal
set_option autoImplicit false
open MeasureTheory Set Filter
open Set MeasureTheory
open scoped NNReal ENNReal
open scoped ENNReal NNReal Topology
open MeasureTheory Set Function Filter ProbabilityTheory
open MeasureTheory Set Filter AvramDividend.Classical
open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open MeasureTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Set Topology AvramDividend.Classical
open Kyprianou.Ch05

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : NNReal → Ω → ℝ) (hY : IsLevyProcess Y P)
    (T : LevyKhintchineTriple)
    (hLK : ∀ t ξ, charFun (P.map (Y t)) ξ =
      Complex.exp (((t : ℝ) : ℂ) * Kyprianou.Ch01.levyTripleExponent T ξ))
    (hBV : T.gaussianVariance = 0 ∧
      (∫⁻ z in Ioo (-1 : ℝ) 1, ENNReal.ofReal |z| ∂T.levyMeasure) < ⊤)
    (hpos : T.levyMeasure (Iio 0) = 0)
    (m : ℝ) (hm : 0 < m)
    (hM : m = ∫ z in Ioi (0 : ℝ), (T.levyMeasure (Ioi z)).toReal ∂volume)
    (d : ℝ) (hd : d = -(T.drift - ∫ z in Ioo (-1 : ℝ) 1, z ∂T.levyMeasure))
    (hnet : m < d)
    (x : ℝ) (hx : 0 < x) (A B : Set ℝ) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    let F := ascendingRecordJumpDistribution T.levyMeasure m
    let r := ENNReal.ofReal (m/d)
    P {w | PassageFinite Y (fun _ => ⊤) x w ∧
      passageOvershoot Y (fun _ => ⊤) x w ∈ A ∧
      x - runningSupremumBefore Y (passageFiniteTime Y (fun _ => ⊤) x w) w ∈ B} =
    r * renewalJointKernel
      (Measure.sum (fun n : ℕ => r^n • renewalConvolutionPower F n)) F x A B := by
  let X : NNReal → Ω → ℝ := fun t w => -Y t w
  let U : LevyKhintchineTriple :=
    ⟨-T.drift,T.gaussianVariance,T.levyMeasure.map (fun z => -z),
      Kyprianou.Ch05.WorkerG.reflectLevyMeasure T.levyMeasure T.levyMeasure_isLevyMeasure⟩
  have hX : IsLevyProcess X P := Kyprianou.Ch05.WorkerG.negateLeanLevyProcess P Y hY
  have hXLK : ∀ t ξ, charFun (P.map (X t)) ξ =
      Complex.exp (((t : ℝ) : ℂ) * Kyprianou.Ch01.levyTripleExponent U ξ) :=
    Kyprianou.Ch05.WorkerG.reflectedProcessLK P Y hY T hLK
  have hNegative : U.levyMeasure (Ici 0) = 0 := by
    change (T.levyMeasure.map (fun z : ℝ => -z)) (Ici 0) = 0
    rw [Measure.map_apply measurable_neg measurableSet_Ici]
    have hpre : (fun z : ℝ => -z) ⁻¹' Ici 0 = Iio 0 ∪ {0} := by
      ext z
      simp only [mem_preimage,mem_Ici,mem_union,mem_Iio,mem_singleton_iff]
      constructor <;> intro h
      · rcases lt_or_eq_of_le (by linarith : z ≤ 0) with h|h <;> simp [h]
      · rcases h with h|h <;> linarith
    rw [hpre]
    apply le_antisymm
    · calc
        _ ≤ T.levyMeasure (Iio 0) + T.levyMeasure {0} := measure_union_le _ _
        _ = 0 := by rw [hpos,T.levyMeasure_isLevyMeasure.1,add_zero]
    · exact zero_le
  obtain ⟨V,hV,hVm,_,hVX⟩ := Kyprianou.Ch04.exercise49AllPathCadlagVersionV1 P X hX
  let Q := P.completion
  let : IsProbabilityMeasure Q := ⟨by change P univ = 1; exact measure_univ⟩
  let Vc : NNReal → NullMeasurableSpace Ω P → ℝ := fun t w => V t w
  have hVc : IsLevyProcess Vc Q := Kyprianou.Ch03.levyProcessCompletionTransportV1 P V hV hVm
  have hVcm (t : NNReal) : Measurable (Vc t) :=
    fun s hs => (hVm t hs).nullMeasurableSet
  have hVcLK (t : NNReal) (ξ : ℝ) : charFun (Q.map (Vc t)) ξ =
      Complex.exp (((t : ℝ) : ℂ) * Kyprianou.Ch01.levyTripleExponent U ξ) := by
    rw [Kyprianou.Ch05.WorkerG.completionMapEq P (V t) (hVm t)]
    have hmap : P.map (V t) = P.map (X t) :=
      Measure.map_congr (hVX.mono fun w hw => hw t)
    rw [hmap,hXLK]
  obtain ⟨G,L,hLV,hc,hσ,hν⟩ := Kyprianou.Ch05.WorkerG.exactNegativeModel Q Vc hVc hVcm U hVcLK hNegative
  have hc' : L.c = -T.drift := hc
  have hσ' : L.σ = 0 := by rw [hσ]; change Real.sqrt (T.gaussianVariance : ℝ) = 0; simp [hBV.1]
  have hν' : L.ν = T.levyMeasure.map (fun z => -z) := hν
  obtain ⟨hLBV,hLd⟩ := Kyprianou.Ch05.WorkerG.reflectedBVDrift L T hc' hσ' hν' hBV.2 hpos
  have hLd' : L.drift = d := hLd.trans hd.symm
  have hdpos : 0 < L.drift := by rw [hLd']; linarith
  have hfin (z : ℝ) (hz : 0 < z) : T.levyMeasure (Ioi z) ≠ ⊤ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (measure_mono (show Ioi z ⊆ {y | z ≤ |y|} from fun y hy =>
      (le_of_lt hy).trans (le_abs_self y)))
    exact T.levyMeasure_isLevyMeasure.measure_setOf_abs_ge_lt_top hz
  have hmean : 0 < derivWithin L.ψ (Ici 0) 0 := by
    rw [WorkerG.reflectedMeanDerivative Q G L hLBV hdpos T.levyMeasure hν' hfin m hm hM,hLd']
    linarith
  have hker := Kyprianou.Ch05.WorkerG.reflectedAvramPhysicalRiskKernel L hLBV hdpos hmean T.levyMeasure
    m hm (hLd' ▸ hnet) hν' hfin hM x hx A B hA hB
  dsimp only at hker
  rw [hLd'] at hker
  let Yc : NNReal → NullMeasurableSpace Ω P → ℝ := fun t w => -L.X t w
  have hcommon : ∀ᵐ w ∂P, ∀ t, Yc t w = Y t w := by
    have hLV' : ∀ᵐ w ∂P, ∀ t, L.X t w = V t w := hLV
    filter_upwards [hLV',hVX] with w hw hv t
    change -L.X t w = Y t w
    rw [hw t,hv t]
    exact neg_neg _
  have heq : {w | PassageFinite Y (fun _ => ⊤) x w ∧
      passageOvershoot Y (fun _ => ⊤) x w ∈ A ∧
      x - runningSupremumBefore Y (passageFiniteTime Y (fun _ => ⊤) x w) w ∈ B} =ᵐ[P]
      {w | PassageFinite Yc (fun _ => ⊤) x w ∧
      passageOvershoot Yc (fun _ => ⊤) x w ∈ A ∧
      x - runningSupremumBefore Yc (passageFiniteTime Yc (fun _ => ⊤) x w) w ∈ B} := by
    filter_upwards [hcommon] with w hw
    change ∀ t, Yc t w = Y t w at hw
    apply propext
    change (PassageFinite Y (fun _ => ⊤) x w ∧
      passageOvershoot Y (fun _ => ⊤) x w ∈ A ∧
      x - runningSupremumBefore Y (passageFiniteTime Y (fun _ => ⊤) x w) w ∈ B) ↔
      (PassageFinite Yc (fun _ => ⊤) x w ∧
      passageOvershoot Yc (fun _ => ⊤) x w ∈ A ∧
      x - runningSupremumBefore Yc (passageFiniteTime Yc (fun _ => ⊤) x w) w ∈ B)
    simp only [PassageFinite,passageOvershoot,passageFiniteTime,
      runningSupremumBefore,strictUpcrossing,hw]
  rw [measure_congr heq]
  exact hker
