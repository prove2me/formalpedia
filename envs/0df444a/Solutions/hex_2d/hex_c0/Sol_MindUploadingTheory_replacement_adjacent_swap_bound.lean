-- Prove2me | solution 1 for MindUploadingTheory.replacement_adjacent_swap_bound
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T02:08:21.469764+00:00
-- url     : https://prove2.me/submissions/2b9e37b6-8a92-4bd6-aacd-33860554ae66

import Definitions.hex_d0.hex_13.Def_MUT_ReplacementWords

open MindUploadingTheory
open scoped BigOperators

private theorem swap_bound {X I : Type} [MetricSpace X]
    (R : I → X → X) (hnonexp : ∀ i x y, dist (R i x) (R i y) ≤ dist x y)
    (i j : I) (κ : ℝ) (hcomm : ∀ x, dist (R i (R j x)) (R j (R i x)) ≤ κ)
    (pre post : List I) (x : X) :
    dist (replacementEval R (pre ++ (i :: j :: post)) x)
      (replacementEval R (pre ++ (j :: i :: post)) x) ≤ κ := by
  induction pre with
  | nil =>
    simpa [replacementEval] using hcomm (replacementEval R post x)
  | cons k pre ih =>
    exact (hnonexp k _ _).trans ih

theorem solution {X I : Type} [MetricSpace X]
    (R : I → X → X)
    (hnonexp : ∀ i x y, dist (R i x) (R i y) ≤ dist x y)
    (i j : I) (κ : ℝ)
    (hcomm : ∀ x, dist (R i (R j x)) (R j (R i x)) ≤ κ)
    (pre post : List I) (x : X) :
    dist (replacementEval R (pre ++ (i :: j :: post)) x)
      (replacementEval R (pre ++ (j :: i :: post)) x) ≤ κ :=
  swap_bound R hnonexp i j κ hcomm pre post x
