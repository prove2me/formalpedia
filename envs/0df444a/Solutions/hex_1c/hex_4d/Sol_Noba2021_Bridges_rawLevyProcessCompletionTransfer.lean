-- Prove2me | solution 1 for Noba2021.Bridges.rawLevyProcessCompletionTransfer
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:35:28.718019+00:00
-- url     : https://prove2.me/submissions/5b4b1c53-c261-4932-9752-b289ac9ddafc

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X) :
    let Xc : ℝ≥0 → NullMeasurableSpace Ω P → ℝ := X
    Kyprianou.Ch06.IsRealLevyProcess P.completion Xc ∧
      ∀ t : ℝ≥0, P.completion.map (Xc t)=P.map (X t) := by
  dsimp only
  have compMap (f : Ω → ℝ) (hf : Measurable f) :
      Measurable (fun ω : NullMeasurableSpace Ω P => f ω) ∧
      P.completion.map (fun ω : NullMeasurableSpace Ω P => f ω)=P.map f := by
    have hc : Measurable (fun ω : NullMeasurableSpace Ω P => f ω) :=
      fun _ hs => (hf hs).nullMeasurableSet
    refine ⟨hc,?_⟩
    ext B hB
    rw [Measure.map_apply hc hB,Measure.map_apply hf hB]
    rfl
  obtain ⟨hM,hZ,hSt,hI,hCad⟩ := hX
  refine ⟨⟨fun t => (compMap _ (hM t)).1,?_,?_,?_,?_⟩,fun t => (compMap _ (hM t)).2⟩
  · exact hZ
  · intro s t
    have hm : Measurable (fun ω => X (s+t) ω-X s ω) := (hM (s+t)).sub (hM s)
    exact (compMap _ hm).2.trans ((hSt s t).trans ((compMap _ (hM t)).2.symm))
  · intro n u hu A hA
    exact hI n u hu A hA
  · exact hCad
