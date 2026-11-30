-- Prove2me | solution 1 for Kyprianou.Ch05.strictClockStoppedProductV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:01:33.504735+00:00
-- url     : https://prove2.me/submissions/4959c151-aea2-4f9b-bd75-b448aa9c69f9

import Theorems.hex_c0.hex_6a.Thm_Kyprianou_Ch05_pathClockStoppedMarkAEMeasurableV1
import Theorems.hex_5c.hex_f7.Thm_Kyprianou_Ch05_isLevyProcess_completion
import Theorems.hex_4e.hex_60.Thm_Kyprianou_Ch05_completionMapEqOfAEMeasurable
import Theorems.hex_d3.hex_c8.Thm_Kyprianou_Ch05_strictPathClockEqFirstHittingV1
import Theorems.hex_5b.hex_29.Thm_Kyprianou_Ch05_completeFirstHittingMarkProductV1
import Theorems.hex_d6.hex_d7.Thm_Kyprianou_Ch02_cadlagWholePathAEMeasurableOfCoordinatesV1
import Theorems.hex_b6.hex_12.Thm_Kyprianou_Ch02_levyCoordinateAEMeasurableV1
import Mathlib
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology
/-- The completed-space first-hitting strong Markov law transfers to the original measure via almost-everywhere equality of the finite clocks and completion-map equality. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (hY : IsLevyProcess Y P)
    (hm : ∀ᵐ w ∂P, Monotone (fun t => Y t w))
    (x : ℝ) (hx : 0 < x)
    (T : ℝ × (NNReal → ℝ) → ENNReal) (hTm : Measurable T)
    (hT : ∀ x f, 0 < x → Monotone f → f 0 = 0 →
      T (x,f) = sInf ((fun t : NNReal => (t : ENNReal)) ''
        {t : NNReal | 0 < t ∧ x < f t}))
    (hfin : ∀ᵐ w ∂P, T (x,fun t => Y t w) ≠ ⊤) :
    let r := fun w => (T (x,fun t => Y t w)).toNNReal
    let I := fun w => (r w,Y (r w) w)
    let V := fun w u => Y (r w+u) w-Y (r w) w
    P.map (fun w => (I w,V w)) = (P.map I).prod (P.map (fun w u => Y u w)) := by
  dsimp only
  let r : Omega → NNReal := fun w => (T (x,fun t => Y t w)).toNNReal
  let I : Omega → NNReal × ℝ := fun w => (r w,Y (r w) w)
  let V : Omega → (NNReal → ℝ) := fun w u => Y (r w+u) w-Y (r w) w
  let W : Omega → (NNReal → ℝ) := fun w t => Y t w
  have hTc : Measurable (fun f : NNReal → ℝ => T (x,f)) :=
    hTm.comp (measurable_const.prodMk measurable_id)
  obtain ⟨hI,hV⟩ := pathClockStoppedMarkAEMeasurableV1 P Y hY
    (fun f => T (x,f)) hTc
  have hW : AEMeasurable W P :=
    Kyprianou.Ch02.cadlagWholePathAEMeasurableOfCoordinatesV1 P Y hY.cadlag_ae
      (Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P Y hY)
  let Y' : NNReal → NullMeasurableSpace Omega P → ℝ := fun t w => Y t w
  let tau := Kyprianou.Ch03.firstHittingTime Y' (Ioi x)
  let r' : NullMeasurableSpace Omega P → NNReal := fun w => (tau w).untopD 0
  let I' : NullMeasurableSpace Omega P → NNReal × ℝ := fun w => (r' w,Y' (r' w) w)
  let V' : NullMeasurableSpace Omega P → (NNReal → ℝ) := fun w u => Y' (r' w+u) w-Y' (r' w) w
  have hY' := isLevyProcess_completion P Y hY
  have heq : ∀ᵐ w : NullMeasurableSpace Omega P ∂P.completion,
      (show ENNReal from tau w) = T (x,fun t => Y t w) := by
    have hm' : ∀ᵐ w : NullMeasurableSpace Omega P ∂P.completion,
        Monotone (fun t => Y' t w) := hm
    filter_upwards [hm'] with w hw
    exact strictPathClockEqFirstHittingV1 Y' w x hx hw (congrFun hY.start_zero w) T hT
  have hf' : ∀ᵐ w : NullMeasurableSpace Omega P ∂P.completion, T (x,fun t => Y t w) ≠ ⊤ := hfin
  have hTauFin : ∀ᵐ w ∂P.completion, tau w ≠ ⊤ := by
    filter_upwards [heq,hf'] with w hw hfw
    intro h
    exact hfw (hw.symm.trans h)
  have hReq : ∀ᵐ w ∂P.completion, r' w = r w := by
    filter_upwards [heq] with w hw
    exact congrArg ENNReal.toNNReal hw
  have hIeq : ∀ᵐ w ∂P.completion, I' w = I w := by
    filter_upwards [hReq] with w hw
    simp only [I',I,Y',hw]
  have hVeq : ∀ᵐ w ∂P.completion, V' w = V w := by
    filter_upwards [hReq] with w hw
    funext u
    simp only [V',V,Y',hw]
  letI : IsProbabilityMeasure P.completion := ⟨(Measure.completion_apply P Set.univ).trans measure_univ⟩
  have hProd := completeFirstHittingMarkProductV1 P.completion Y' hY' x hTauFin
  have hJoint : (fun w => (I' w,V' w)) =ᵐ[P.completion] fun w => (I w,V w) := by
    filter_upwards [hIeq,hVeq] with w hi hv
    rw [hi,hv]
  change P.map (fun w => (I w,V w)) = (P.map I).prod (P.map W)
  calc
    _ = P.completion.map (fun w : NullMeasurableSpace Omega P => (I w,V w)) :=
      (completionMapEqOfAEMeasurable P _ (hI.prodMk hV)).symm
    _ = P.completion.map (fun w => (I' w,V' w)) := Measure.map_congr hJoint.symm
    _ = (P.completion.map I').prod (P.completion.map (fun w u => Y' u w)) := hProd
    _ = _ := by
      have hmapI : P.completion.map I' = P.map I :=
        (Measure.map_congr hIeq).trans (completionMapEqOfAEMeasurable P I hI)
      have hmapW : P.completion.map (fun (w : NullMeasurableSpace Omega P) (u : NNReal) => Y' u w) = P.map W :=
        completionMapEqOfAEMeasurable P W hW
      rw [hmapI,hmapW]
