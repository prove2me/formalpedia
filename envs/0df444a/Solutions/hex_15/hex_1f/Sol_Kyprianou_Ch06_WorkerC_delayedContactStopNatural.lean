-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.delayedContactStopNatural
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T17:19:18.934637+00:00
-- url     : https://prove2.me/submissions/220f1c99-61f8-412c-9a3a-5c9447ab4ccd

import Theorems.hex_8c.hex_4d.Thm_Kyprianou_Ch06_WorkerC_runningMaximumAdaptedRightContinuous
import Theorems.hex_e3.hex_77.Thm_Kyprianou_Ch06_WorkerC_delayedAdaptedOpenLevelStopAndValue
import Theorems.hex_97.hex_12.Thm_Kyprianou_Ch06_WorkerC_delayedContactFromApproximateClocks
import Theorems.hex_d4.hex_fa.Thm_Kyprianou_Ch03_monotoneStoppingSupValuesLimitV1
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- Delayed exact maximum contacts are attained stopping times in the
completed natural filtration, by quasi-left-continuity. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hNatural : Kyprianou.Ch03.IsCompletedNaturalFiltration P (fun t w => if t = 0 then 0 else X t w) F)
    (hF : IsFiltration (fun t => F t) ∧ IsRightContinuousFiltration (fun t => F t))
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t, @Measurable Omega Real (F t) inferInstance (X t))
    (a : NNReal) :
    let C : Omega → WithTop NNReal := fun w => sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
      {t | a ≤ t ∧ X t w = runningMaximum X t w})
    IsStopTime (fun t => F t) C ∧
      (∀ᵐ w ∂P, C w ≠ ⊤ → a ≤ (C w).untopD 0 ∧
        X ((C w).untopD 0) w = runningMaximum X ((C w).untopD 0) w) := by
  classical
  dsimp only
  let U : NNReal → Omega → Real := fun t w => X t w - runningMaximum X t w
  obtain ⟨hM,hMr⟩ := Kyprianou.Ch06.WorkerC.runningMaximumAdaptedRightContinuous
    P (fun t => F t) X hX hF.1 hComplete hAdapted
  have hUr : ∀ᵐ w ∂P, ∀ t : NNReal, ContinuousWithinAt (fun u => U u w) (Ici t) t := by
    filter_upwards [hX.2.2.2.2,hMr] with w hw hm
    intro t
    exact (hw t).1.sub (hm t)
  have hUa (t : NNReal) : @Measurable Omega Real (F t) inferInstance (U t) :=
    (hAdapted t).sub (hM t)
  let T : Nat → Omega → WithTop NNReal := fun n w =>
    sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
      {t | a ≤ t ∧ -(1 / ((n : Real)+1)) < U t w})
  have hStop (n : Nat) : IsStopTime (fun t => F t) (T n) :=
    (Kyprianou.Ch06.WorkerC.delayedAdaptedOpenLevelStopAndValue P (fun t => F t)
      U hUr hF hComplete hUa a (-(1 / ((n : Real)+1)))).1
  have hV (n : Nat) : ∀ᵐ w ∂P, T n w ≠ ⊤ →
      -(1 / ((n : Real)+1)) ≤ U ((T n w).untopD 0) w := by
    filter_upwards [(Kyprianou.Ch06.WorkerC.delayedAdaptedOpenLevelStopAndValue
      P (fun t => F t) U hUr hF hComplete hUa a (-(1 / ((n : Real)+1)))).2] with w hw
    exact fun hf => (hw hf).2
  have hMono (w : Omega) : Monotone (fun n => T n w) := by
    intro n m hnm
    change sInf _ ≤ sInf _
    apply le_sInf
    rintro _ ⟨t,⟨ht,hx⟩,rfl⟩
    refine sInf_le ⟨t,⟨ht,?_⟩,rfl⟩
    have h := one_div_le_one_div_of_le (show 0 < (n : Real)+1 by positivity)
      (show (n : Real)+1 ≤ (m : Real)+1 by exact_mod_cast Nat.succ_le_succ hnm)
    linarith
  let Y : NNReal → Omega → Real := fun t w => if t = 0 then 0 else X t w
  have hy := Kyprianou.Ch06.Bridges.realLevySourceToPublished P X hX
  have hlim := Kyprianou.Ch03.monotoneStoppingSupValuesLimitV1 P F Y hy hNatural T hStop hMono
  let S : Omega → WithTop NNReal := fun w => ⨆ n,T n w
  let C : Omega → WithTop NNReal := fun w => sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
    {t | a ≤ t ∧ X t w = runningMaximum X t w})
  have hSC : ∀ᵐ w ∂P, S w = C w ∧
      (S w ≠ ⊤ → a ≤ (S w).untopD 0 ∧ X ((S w).untopD 0) w =
        runningMaximum X ((S w).untopD 0) w) := by
    filter_upwards [hlim,ae_all_iff.mpr hV,hX.2.1,hX.2.2.2.2] with w hl hv h0 hw
    have he (t : NNReal) : Y t w = X t w := by
      by_cases ht : t = 0 <;> simp [Y,ht,h0]
    have hb (t : NNReal) : BddAbove ((fun u => X u w) '' Icc 0 t) := by
      obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
        (fun u => X u w) (fun u => (hw u).1) (fun u => by
          rcases (hw u).2 with h | h
          · subst u; exact ⟨X 0 w,by simp⟩
          · exact h) t
      exact ⟨b,fun y ⟨u,hu,hy⟩ => hy ▸ hb ⟨⟨u,hu⟩,rfl⟩⟩
    apply Kyprianou.Ch06.WorkerC.delayedContactFromApproximateClocks X w a (fun n => T n w)
      (fun n => rfl) hb hv
    intro hf
    simpa only [he] using hl hf
  have hs : IsStopTime (fun t => F t) S := by
    intro t
    have he : {w | S w ≤ (t : WithTop NNReal)} = ⋂ n : Nat, {w | T n w ≤ (t : WithTop NNReal)} := by
      ext w
      change (⨆ n, T n w) ≤ (t : WithTop NNReal) ↔ w ∈ ⋂ n : Nat, {w | T n w ≤ (t : WithTop NNReal)}
      rw [mem_iInter]
      exact iSup_le_iff
    rw [he]
    exact MeasurableSet.iInter (fun n => hStop n t)
  refine ⟨?_,?_⟩
  · intro t
    let A := {w | C w ≤ (t : WithTop NNReal)}
    let B := {w | S w ≤ (t : WithTop NNReal)}
    have he : A =ᵐ[P] B := by
      filter_upwards [hSC] with w hw
      apply propext
      change C w ≤ (t : WithTop NNReal) ↔ S w ≤ (t : WithTop NNReal)
      rw [hw.1]
    have hnull1 : P (A \ B) = 0 := by
      apply measure_mono_null (t := {w | ¬ (w ∈ A ↔ w ∈ B)})
      · intro w hw h; exact hw.2 (h.mp hw.1)
      · exact ae_iff.mp (he.mono fun w hw => Iff.of_eq hw)
    have hnull2 : P (B \ A) = 0 := by
      apply measure_mono_null (t := {w | ¬ (w ∈ A ↔ w ∈ B)})
      · intro w hw h; exact hw.2 (h.mpr hw.1)
      · exact ae_iff.mp (he.mono fun w hw => Iff.of_eq hw)
    have hB : @MeasurableSet Omega (F t) B := hs t
    have hAB : A = (B \ (B \ A)) ∪ (A \ B) := by ext w; simp; tauto
    rw [show {w | C w ≤ (t : WithTop NNReal)} = A from rfl,hAB]
    exact (hB.diff (hComplete t _ hnull2)).union (hComplete t _ hnull1)
  · filter_upwards [hSC] with w hw
    change C w ≠ ⊤ → a ≤ (C w).untopD 0 ∧ X ((C w).untopD 0) w = runningMaximum X ((C w).untopD 0) w
    rw [← hw.1]
    exact hw.2
