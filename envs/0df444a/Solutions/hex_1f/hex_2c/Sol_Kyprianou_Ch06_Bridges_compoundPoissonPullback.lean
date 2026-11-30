-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.compoundPoissonPullback
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T12:23:58.537548+00:00
-- url     : https://prove2.me/submissions/b8a8fe22-b5a4-4b08-ab3e-76e5907a2d2b

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- A measure-preserving pullback of a compound Poisson process preserves
the simultaneous representation and every count and mark law. -/
theorem solution {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    (P : Measure Ω) (Q : Measure Λ) (f : Ω → Λ) (hf : Measurable f)
    (hmap : P.map f = Q) (X : NNReal → Λ → ℝ)
    (hX : Kyprianou.Ch06.IsCompoundPoissonProcess Q X) :
    Kyprianou.Ch06.IsCompoundPoissonProcess P (fun t w => X t (f w)) := by
  have hm (A : Set Λ) (hA : MeasurableSet A) : P (f ⁻¹' A) = Q A := by
    rw [← hmap, Measure.map_apply hf hA]
  rcases hX with hz | ⟨r,N,Y,hr,hN,hY,hlaw,hsum,hiid,hi,hinc,hind,hcross⟩
  · left
    rw [← hmap] at hz
    exact ae_of_ae_map hf.aemeasurable hz
  · right
    refine ⟨r,fun t w => N t (f w),fun i w => Y i (f w),hr,
      fun t => (hN t).comp hf,fun i => (hY i).comp hf,?_,?_,?_,?_,?_,?_,?_⟩
    · intro t n
      change P (f ⁻¹' {z | N t z = n}) = _
      rw [hm {z | N t z = n} ((hN t) (measurableSet_singleton n))]
      exact hlaw t n
    · rw [← hmap] at hsum
      exact ae_of_ae_map hf.aemeasurable hsum
    · intro i j
      change P.map (Y i ∘ f) = P.map (Y j ∘ f)
      rw [← Measure.map_map (hY i) hf, ← Measure.map_map (hY j) hf,hmap,hiid]
    · intro n A hA
      change P (f ⁻¹' {z | ∀ i : Fin n, Y i z ∈ A i}) =
        ∏ i : Fin n, P (f ⁻¹' {z | Y i z ∈ A i})
      have hs : MeasurableSet {z | ∀ i : Fin n, Y i z ∈ A i} :=
        by
          rw [show {z | ∀ i : Fin n, Y i z ∈ A i} = ⋂ i : Fin n, Y i ⁻¹' A i by
            ext z; simp]
          exact MeasurableSet.iInter fun i => hY i (hA i)
      rw [hm _ hs,hi n A hA]
      exact Finset.prod_congr rfl fun i _ => (hm _ (hY i (hA i))).symm
    · intro s t n
      change P (f ⁻¹' {z | N (s+t) z - N s z = n}) = _
      rw [hm {z | N (s+t) z - N s z = n} (((hN (s+t)).sub (hN s)) (measurableSet_singleton n))]
      exact hinc s t n
    · intro k times ht counts hc
      change P (f ⁻¹' {z | ∀ i : Fin k, N (times i.succ) z -
        N (times i.castSucc) z ∈ counts i}) =
        ∏ i : Fin k, P (f ⁻¹' {z | N (times i.succ) z -
          N (times i.castSucc) z ∈ counts i})
      have hs (i : Fin k) : MeasurableSet {z | N (times i.succ) z -
        N (times i.castSucc) z ∈ counts i} :=
        ((hN _).sub (hN _)) (hc i)
      have hall : MeasurableSet {z | ∀ i : Fin k, N (times i.succ) z -
        N (times i.castSucc) z ∈ counts i} := by
        rw [show {z | ∀ i : Fin k, N (times i.succ) z - N (times i.castSucc) z ∈ counts i} =
          ⋂ i : Fin k, {z | N (times i.succ) z - N (times i.castSucc) z ∈ counts i} by
            ext z; simp]
        exact MeasurableSet.iInter hs
      rw [hm _ hall, hind k times ht counts hc]
      exact Finset.prod_congr rfl fun i _ => (hm _ (hs i)).symm
    · intro k m times counts A hA
      change P (f ⁻¹' {z | (∀ j : Fin k, N (times j) z = counts j) ∧
        (∀ i : Fin m, Y i z ∈ A i)}) =
        P (f ⁻¹' {z | ∀ j : Fin k, N (times j) z = counts j}) *
        P (f ⁻¹' {z | ∀ i : Fin m, Y i z ∈ A i})
      have hC : MeasurableSet {z | ∀ j : Fin k, N (times j) z = counts j} :=
        by
          rw [show {z | ∀ j : Fin k, N (times j) z = counts j} = ⋂ j : Fin k, N (times j) ⁻¹' {counts j} by
            ext z; simp]
          exact MeasurableSet.iInter fun j => hN (times j) (measurableSet_singleton (counts j))
      have hA' : MeasurableSet {z | ∀ i : Fin m, Y i z ∈ A i} :=
        by
          rw [show {z | ∀ i : Fin m, Y i z ∈ A i} = ⋂ i : Fin m, Y i ⁻¹' A i by
            ext z; simp]
          exact MeasurableSet.iInter fun i => hY i (hA i)
      rw [hm {z | (∀ j : Fin k, N (times j) z = counts j) ∧ (∀ i : Fin m, Y i z ∈ A i)} (hC.inter hA'), hm _ hC, hm _ hA']
      exact hcross k m times counts A hA
