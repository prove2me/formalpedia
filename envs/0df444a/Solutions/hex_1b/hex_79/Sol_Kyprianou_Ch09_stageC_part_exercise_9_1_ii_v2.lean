-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_part_exercise_9_1_ii_v2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T03:20:44.738235+00:00
-- url     : https://prove2.me/submissions/ea436c35-867c-4309-9103-1441c61c0f50

import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean
import Theorems.hex_47.hex_77.Thm_Kyprianou_Ch09_McKean_sourceProcessNegation
import Theorems.hex_d8.hex_a3.Thm_Kyprianou_Ch09_McKean_mckeanActualKilledInfimum
import Theorems.hex_4b.hex_90.Thm_Kyprianou_Ch09_McKean_mckeanStoppedHinge
import Theorems.hex_15.hex_9b.Thm_Kyprianou_Ch09_McKean_mckeanCandidateInfimumEnvelope
import Theorems.hex_8c.hex_28.Thm_Kyprianou_Ch09_stageC_result_9_2_v2
import Theorems.hex_d7.hex_b0.Thm_Kyprianou_Ch09_AppellLane_sourceWeakPassageAdmissibleStop
import Theorems.hex_9f.hex_1d.Thm_Kyprianou_Ch09_AppellLane_finiteWeakContact
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch09.B1
open scoped NNReal Topology
set_option autoImplicit false

theorem solution {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
    (q : ℝ) (hX : SourceModel P X F) (hClock : AEMeasurable e ν)
    (hDomain : Exercise91Domain P ν X q e) :
    let m := ∫ pair : Ω × E, Real.exp (-pathSupAt X (e pair.2) pair.1) ∂(P.prod ν)
    0 < m ∧ m ≤ 1 ∧
      ∀ x : ℝ,
        let z := -Real.log m
        let τ := fun ω => firstWeakAbove (fun t ξ => x + X t ξ) z ω
        AdmissibleStop F τ ∧
        optionValue P F X exercise91Gain q x (fun _ => 0) =
          (∫ ω, stoppedGain X exercise91Gain q x (fun _ => 0) τ ω ∂P) := by
  intro m
  let Y := fun t w => -X t w
  have h1 : (0:ℝ) < 1 := zero_lt_one
  obtain ⟨hY,hDomainY,hInf,hG,hValue,_⟩ := Kyprianou.Ch09.McKean.sourceProcessNegation
    P ν F X e q hX hDomain
  let mY := killedInfimumMoment P ν Y e
  have hM : mY = m := by
    unfold mY killedInfimumMoment m
    apply integral_congr_ae
    filter_upwards [] with p
    congr 1
    exact hInf (e p.2) p.1
  have hs := Kyprianou.Ch09.stageC_result_9_2_v2 P ν F Y e q 1 hY hClock h1 hDomainY
  have hmp : 0 < mY := hs.1
  have hm1 : mY ≤ 1 := hs.2.1
  refine ⟨hM ▸ hmp,hM ▸ hm1,?_⟩
  intro x z τ
  let zY := Real.log (1*mY)
  have hz : zY = -z := by simp [zY,z,hM]
  let τY := firstStrictBelow (fun t ξ => -x + Y t ξ) zY
  let VY := mckeanPutFormula P ν Y e 1
  have hτ : AdmissibleStop F τ := by
    have hEq : τ = firstWeakAbove X (z-x) := by
      funext w
      unfold τ firstWeakAbove
      congr 1
      ext t
      constructor
      · rintro ⟨s,hs,rfl⟩
        exact ⟨s,by linarith,rfl⟩
      · rintro ⟨s,hs,rfl⟩
        exact ⟨s,by linarith,rfl⟩
    rw [hEq]
    exact Kyprianou.Ch09.AppellLane.sourceWeakPassageAdmissibleStop P F X hX _
  have hLe : ∀ᵐ w ∂P, τ w ≤ τY w := by
    filter_upwards [] with w
    apply le_sInf
    rintro _ ⟨t,_,ht,rfl⟩
    have ht' : z ≤ x + X t w := by
      rw [hz] at ht
      have : -x + -X t w < -z := ht
      linarith
    exact sInf_le ⟨t,ht',rfl⟩
  have hV := (hs.2.2 (-x)).2.1
  have hStay := (Kyprianou.Ch09.McKean.mckeanStoppedHinge P ν F Y e q 1
    hY hClock h1 hDomainY (-x)).2 τ hτ hLe
  obtain ⟨hI,hI0⟩ := Kyprianou.Ch09.McKean.mckeanActualKilledInfimum P ν F Y e q 1
    hY hClock h1 hDomainY
  have hTouch := (Kyprianou.Ch09.McKean.mckeanCandidateInfimumEnvelope
    (P.prod ν) (fun p : Ω × E => pathInfAt Y (e p.2) p.1) hI hI0 1 h1).2.2.2.2.1
  change ∀ y : ℝ, y ≤ zY → VY y = putGain 1 y at hTouch
  have hPay : stoppedGain Y VY q (-x) (fun _ => 0) τ =ᵐ[P]
      stoppedGain X exercise91Gain q x (fun _ => 0) τ := by
    filter_upwards [hX.1.cadlag_ae] with w hw
    unfold stoppedGain
    induction ht : τ w using WithTop.recTopCoe with
    | top => rfl
    | coe t =>
      have hA : z ≤ x+X t w := Kyprianou.Ch09.AppellLane.finiteWeakContact
        (fun s => x+X s w) z t (continuousWithinAt_const.add (hw t).1) ht
      have hB : -x + Y t w ≤ zY := by rw [hz]; change -x + -X t w ≤ -z; linarith
      change Real.exp (-q * (t : ℝ)) * VY (-x + Y t w) =
        Real.exp (-q * (t : ℝ)) * exercise91Gain (x + X t w)
      rw [hTouch _ hB, hG]
      simp only [Y,neg_add]
  refine ⟨hτ,?_⟩
  rw [hValue x, hV, ← hStay]
  exact integral_congr_ae hPay
