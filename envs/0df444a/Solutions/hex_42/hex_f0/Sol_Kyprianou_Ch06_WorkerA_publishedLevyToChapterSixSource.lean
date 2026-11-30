-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.publishedLevyToChapterSixSource
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:22:19.896713+00:00
-- url     : https://prove2.me/submissions/6532d89f-7a88-4f8c-ae9f-572538399396

import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Probability.Independence.Basic
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The published genuine Lévy interface implies the Chapter 6 source interface. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] (X : NNReal → Omega → Real)
    (hX : IsLevyProcess X P) (hm : ∀ t, Measurable (X t)) :
    Kyprianou.Ch06.IsRealLevyProcess P X := by
  refine ⟨hm,?_,?_,?_,?_⟩
  · exact Eventually.of_forall fun w => congrFun hX.start_zero w
  · intro s t
    have h := (hX.stationary_increments s t).map_eq
    change P.map (fun w => X (s+t) w - X s w) =
      P.map (fun w => X t w - X 0 w) at h
    simpa [hX.start_zero] using h
  · intro n times ht A hA
    have h : iIndepFun (fun i : Fin n => fun w => X (times i.succ) w -
      X (times i.castSucc) w) P := hX.indep_increments n times ht.monotone
    have hi := h.measure_inter_preimage_eq_mul Finset.univ
      (sets := A) (fun i _ => hA i)
    have he : (⋂ i ∈ (Finset.univ : Finset (Fin n)),
        (fun w => X (times i.succ) w - X (times i.castSucc) w) ⁻¹' A i) =
        {w | ∀ i : Fin n, X (times i.succ) w - X (times i.castSucc) w ∈ A i} := by
      ext w
      simp only [mem_iInter,Finset.mem_univ,true_implies,mem_preimage,mem_ofPred_eq]
    rwa [he] at hi
  · filter_upwards [hX.cadlag_ae] with w hw
    intro t
    exact ⟨(hw t).1,Or.inr (hw t).2⟩
