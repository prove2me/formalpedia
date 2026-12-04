-- Prove2me | solution 1 for intrinsicJumpMeasureAddContinuousPathV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T14:02:24.112809+00:00
-- url     : https://prove2.me/submissions/d65f458a-3757-42e4-9436-d652aaa358bf

import Definitions.hex_d3.hex_0d.Def_Kyprianou_Ch04_PathJumpAndItoIntegral
import Theorems.hex_a5.hex_83.Thm_Kyprianou_Ch02_cadlagJumpOfAddContinuousV1
open MeasureTheory Set
open scoped NNReal
set_option autoImplicit false

private theorem intrinsicJumpMeasureCongrOfAllIncrementsV1
    {Ω Ω' : Type} (X L : NNReal → Ω → ℝ) (Y K : NNReal → Ω' → ℝ)
    (w : Ω) (v : Ω') (h : ∀ t, X t w - L t w = Y t v - K t v) :
    Kyprianou.Ch04.pathJumpMeasure X L w = Kyprianou.Ch04.pathJumpMeasure Y K v := by
  unfold Kyprianou.Ch04.pathJumpMeasure
  have he : {t : NNReal | 0 < t ∧ X t w ≠ L t w} = {t : NNReal | 0 < t ∧ Y t v ≠ K t v} := by
    ext t
    simp only [mem_ofPred_eq]
    have hn : (X t w ≠ L t w) ↔ (Y t v ≠ K t v) := by
      rw [← sub_ne_zero (a := X t w), ← sub_ne_zero (a := Y t v), h t]
    rw [hn]
  have hf : (fun t : NNReal => ((t : ℝ), X t w - L t w)) =
      (fun t : NNReal => ((t : ℝ), Y t v - K t v)) := by
    funext t
    rw [h t]
  rw [he,hf]

theorem solution
    (f g : NNReal → ℝ) (hf : ProbabilityTheory.IsCadlag f) (hg : Continuous g)
    (h0 : Function.leftLim f 0 = f 0)
    (h0' : Function.leftLim (fun t => f t + g t) 0 = f 0 + g 0) :
    Kyprianou.Ch04.pathJumpMeasure (fun t (_ : Unit) => f t + g t)
      (fun t (_ : Unit) => Function.leftLim (fun u => f u + g u) t) () =
    Kyprianou.Ch04.pathJumpMeasure (fun t (_ : Unit) => f t)
      (fun t (_ : Unit) => Function.leftLim f t) () := by
  apply intrinsicJumpMeasureCongrOfAllIncrementsV1
  intro t
  rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with h | h
  · subst t
    simp [h0,h0']
  · exact Kyprianou.Ch02.cadlagJumpOfAddContinuousV1 f g hf hg t h

