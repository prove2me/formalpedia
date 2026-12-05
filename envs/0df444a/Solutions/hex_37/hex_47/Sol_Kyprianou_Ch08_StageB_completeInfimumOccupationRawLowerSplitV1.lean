-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.completeInfimumOccupationRawLowerSplitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:41:28.294453+00:00
-- url     : https://prove2.me/submissions/7a80728a-f76b-4f4f-b83f-34f087bb5960

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_f5.hex_69.Thm_Kyprianou_Ch08_StageB_sourceCompletedNaturalGOUFiltrationV1
import Theorems.hex_c4.hex_28.Thm_Kyprianou_Ch03_completedNaturalLevyFiltrationRightContinuous
import Theorems.hex_23.hex_96.Thm_Kyprianou_Ch08_StageB_strictPassageStoppingTimeWithPastNullSetsV1
import Theorems.hex_30.hex_0c.Thm_Kyprianou_Ch08_StageB_infimumReflectionBeforeRawLowerAndAtContactV1
import Theorems.hex_e5.hex_7c.Thm_Kyprianou_Ch08_StageB_infimumReflectionRestartAtCurrentHeightV1
import Theorems.hex_97.hex_58.Thm_Kyprianou_Ch08_StageB_stoppedInfimumReflectedOccupationSplitV1
import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem lowerSplitBdd (f : ℝ≥0 → ℝ) (hf : IsCadlag f) (T : ℝ≥0) :
    BddBelow {z : ℝ | ∃ s : ℝ≥0, s ≤ T ∧ z = f s} := by
  have hn : IsCadlag (fun s => -f s) := by
    intro t
    obtain ⟨y, hy⟩ := (hf t).2
    exact ⟨(hf t).1.neg, ⟨-y, hy.neg⟩⟩
  obtain ⟨b, hb⟩ := Kyprianou.Ch01.cadlag_runningSup_bddAbove (fun s => -f s) hn T
  refine ⟨-b, ?_⟩
  rintro z ⟨s,hs,rfl⟩
  have hh : -f s ≤ b := hb ⟨s,hs,rfl⟩
  linarith only [hh]

theorem solution (Ω : Type) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [P.IsComplete] (D : SpectrallyNegativeModel Ω P) (q x : ℝ)
    (hq : 0 < q) (hx : 0 ≤ x)
    (V₀ Vk : Measure ℝ) (hV₀ : IsResolvent P (reflectAtInf D.X 0) q V₀)
    (hVk : IsHalflineKilledResolvent P (shifted D.X x) q Vk) :
    Integrable (fun ω => discountedAt q (tauMinus (shifted D.X x) 0 ω)) P ∧
    IsResolvent P (reflectAtInf D.X x) q (Vk + ENNReal.ofReal (downExpectation P D.X q x) • V₀) := by
  obtain ⟨F,hF,_,hNull,hPast⟩ := sourceCompletedNaturalGOUFiltrationV1 Ω P D
  haveI : F.IsRightContinuous :=
    Kyprianou.Ch03.completedNaturalLevyFiltrationRightContinuous P D.X D.levy F hF
  let τ := tauMinus (shifted D.X x) 0
  let N : ℝ≥0 → Ω → ℝ := fun t w => -shifted D.X x t w
  have hτEq : tauPlus N 0 = τ := by
    funext ω
    change tauPlus N 0 ω = tauMinus (shifted D.X x) 0 ω
    unfold tauPlus tauMinus
    congr 1
    ext s
    simp only [mem_ofPred_eq,N,neg_pos]
  have hτ : MeasureTheory.IsStoppingTime F τ := by
    rw [← hτEq]
    exact strictPassageStoppingTimeWithPastNullSetsV1 P F N 0
      (fun s t h => (measurable_const.add (hPast s t h)).neg) hNull
      (D.levy.cadlag_ae.mono fun ω h t => (continuousWithinAt_const.add (h t).1).neg)
  have hG : ∀ᵐ ω ∂P,
    (∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω → reflectAtInf D.X x t ω = shifted D.X x t ω) ∧
      ∀ r : ℝ≥0, τ ω = (r : WithTop ℝ≥0) → ∀ t : ℝ≥0,
        reflectAtInf D.X x (r+t) ω =
          reflectAtInf (fun s w => D.X (r+s) w - D.X r w) 0 t ω := by
    filter_upwards [D.levy.cadlag_ae] with ω hω
    let f : ℝ≥0 → ℝ := fun t => D.X t ω
    have hb := lowerSplitBdd f hω
    have h := infimumReflectionBeforeRawLowerAndAtContactV1 f x hx
      (congrFun D.levy.start_zero ω) (fun t => (hω t).1) hb
    refine ⟨fun t ht => h.1 t ht,?_⟩
    intro r hr t
    have h0 : reflectAtInf (fun s (_ : Unit) => f s) x r () = 0 := h.2 r hr
    have hh := infimumReflectionRestartAtCurrentHeightV1 f x r t hb
    rw [h0] at hh
    exact hh
  obtain ⟨hI,U,hPre,_,_,hSplit⟩ :=
    stoppedInfimumReflectedOccupationSplitV1 Ω P D.X D.levy F hF
      (fun t => (hPast t t le_rfl).mono (F.le t) le_rfl) τ hτ q x 0 hq hx le_rfl univ
      MeasurableSet.univ (Eventually.of_forall (fun _ _ _ => mem_univ _))
      (hG.mono fun _ h => h.2) V₀ hV₀
  refine ⟨hI,hq.le,?_⟩
  intro A hA
  have hUV : U A = Vk A := by
    rw [hPre A hA,hVk.2 A hA]
    apply lintegral_congr
    intro t
    apply congrArg (fun e : ℝ≥0∞ => ENNReal.ofReal (Real.exp (-q * (t : ℝ))) * e)
    apply measure_congr
    filter_upwards [hG] with ω hω
    apply propext
    exact ⟨fun ⟨ht, h⟩ => ⟨ht, hω.1 t ht ▸ h⟩,
      fun ⟨ht, h⟩ => ⟨ht, (hω.1 t ht).symm ▸ h⟩⟩
  rw [hSplit A hA, hUV]
  rfl
