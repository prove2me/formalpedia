-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.result_10_14_v4
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-09T12:53:42.641332+00:00
-- url     : https://prove2.me/submissions/c65f67cb-1de7-4254-9a00-31930e6e6db8

import Definitions.hex_bb.hex_dc.Def_Kyprianou_Ch10_Round31
import Theorems.hex_30.hex_57.Thm_Kyprianou_Ch10_Round21_result_10_14_v3

set_option autoImplicit false
open MeasureTheory Set Filter Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyDensity levyNaturalPast populationDensity)
open scoped ENNReal NNReal Topology

/-- Lemma 10.14 of Kyprianou (2006), Chapter 10: the faithful source type with
the two documented guards, the pinned filtrations and the almost-sure
right-continuity of the population under the tilted law.

The two path-measure equalities are the Proved donor
`Kyprianou.Ch10.Round21.result_10_14_v3`, applied after the pinning translates
the tilt identity from the candidate law own filtration to the natural past.
No new mathematics: the content of the closure is the interface of the donor
plus one equation per law per time. -/
theorem solution :
    ∀ (ΩX ΩY : Type) [MeasurableSpace ΩX] [MeasurableSpace ΩY]
      (X : Levy.PositiveJumpPaths ΩX) (Y : CSBPRaw ΩY) (T : Mechanism.Parameters)
      (XC : Time → Conditioning.CandidateLaw ΩX) (YC : Time → Conditioning.CandidateLaw ΩY),
      Kyprianou.Ch10.Round31.certLemma10_14_pinned X Y T XC YC := by
  intro ΩX ΩY instX instY X Y T XC YC
  intro hX hK hB hM hCd hID hCrit hk hA hXY hPin hRC
  have hXYprime : ∀ x : Time, 0 < x →
      (XC x).original = X.law (x : ℝ) ∧
      (YC x).original = Y.law x ∧
      Conditioning.HasConditionedProbability (XC x) ∧
      Conditioning.HasConditionedProbability (YC x) ∧
      (∀ (t : Time) (A : Set ΩX),
        0 < t → @MeasurableSet ΩX (Kyprianou.Ch10.StageDConditioning.levyNaturalPast X t) A →
          (XC x).tilted A =
            ∫⁻ ω in A, levyDensity X x t ω ∂ X.law (x : ℝ)) ∧
      (∀ (t : Time) (A : Set ΩY),
        0 < t → @MeasurableSet ΩY (naturalPast Y t) A →
          (YC x).tilted A =
            ∫⁻ ω in A, populationDensity Y 0 x t ω ∂ Y.law x) := by
    intro x hx
    have hx1 := hXY x hx
    refine ⟨hx1.1, hx1.2.1, hx1.2.2.1, hx1.2.2.2.1, ?_, ?_⟩
    · intro t A ht hA
      have hpX : (XC x).filtration t = Kyprianou.Ch10.StageDConditioning.levyNaturalPast X t :=
        hPin x t |>.1
      have hAfilt : @MeasurableSet ΩX ((XC x).filtration t) A := by
        unfold MeasurableSet at hA ⊢
        simp only [← hpX] at hA
        exact hA
      exact hx1.2.2.2.2.1 t A ht hAfilt
    · intro t A ht hA
      have hpY : (YC x).filtration t = naturalPast Y t := hPin x t |>.2
      have hAfilt : @MeasurableSet ΩY ((YC x).filtration t) A := by
        unfold MeasurableSet at hA ⊢
        simp only [← hpY] at hA
        exact hA
      exact hx1.2.2.2.2.2 t A ht hAfilt
  exact Kyprianou.Ch10.Round21.result_10_14_v3 ΩX ΩY instX instY X Y T XC YC
    hX hK hB hM hCd hID hCrit hk hA hXYprime hRC
