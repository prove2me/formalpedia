-- Prove2me | solution 1 for Kyprianou.Ch07.firstSuccessfulTrialLowerBoundV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T15:58:31.032295+00:00
-- url     : https://prove2.me/submissions/143537fc-8891-495f-b6fa-0c1e8b2075ad

import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.GiryMonad
open MeasureTheory Filter Set
open scoped ENNReal NNReal
set_option autoImplicit false
theorem solution
    {Ω J : Type} [MeasurableSpace Ω] [Countable J]
    (μ : Measure Ω) (A B : J → Set Ω) (G : Set Ω) (p : ENNReal)
    (hA : ∀ i, MeasurableSet (A i)) (hB : ∀ i, MeasurableSet (B i))
    (hdis : Pairwise fun i j => Disjoint (A i) (A j))
    (hcond : ∀ i, μ (A i ∩ B i) = p * μ (A i))
    (hinc : ∀ i, A i ∩ B i ⊆ G) : p * μ (⋃ i, A i) ≤ μ G := by
  have disjointA := hdis
  have hd : Pairwise fun i j => Disjoint (A i ∩ B i) (A j ∩ B j) :=
    fun _ _ h => (disjointA h).mono inter_subset_left inter_subset_left
  calc
    p * μ (⋃ i, A i) = μ (⋃ i, A i ∩ B i) := by
      rw [measure_iUnion hdis hA, measure_iUnion hd (fun i => (hA i).inter (hB i)),
        ← ENNReal.tsum_mul_left]
      congr 1
      funext i
      exact (hcond i).symm
    _ ≤ μ G := measure_mono (iUnion_subset hinc)

