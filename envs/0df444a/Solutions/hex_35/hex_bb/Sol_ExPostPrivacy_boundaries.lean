-- Prove2me | solution 1 for ExPostPrivacy.boundaries
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:29:21.32392+00:00
-- url     : https://prove2.me/submissions/4611a694-d264-4a1b-80ba-0e758b0054e8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_56.hex_fe.Thm_ExPostPrivacy_whitehouse_grid
import Theorems.hex_d4.hex_f2.Thm_ExPostPrivacy_whitehouse_theorem_3_6

open MeasureTheory ProbabilityTheory Finset ExPostPrivacy
open scoped ENNReal NNReal

theorem solution {X : Type} {d : ℕ} (adj : X → X → Prop) (f : X → Vec d)
    (D γ β a b : ℝ) (hD : 0 < D) (hγ : 0 < γ) (hb : 0 < β) (hb' : β < 1)
    (ha : 0 < a) (hc : 0 < b) (hab : 2*a*b = Real.log (1/β))
    (hf : ∀ x x', adj x x' → square (f x - f x') ≤ D^2)
    (g : Schedule) (μ : Measure (Trace d)) (hm : BrownianPath g μ) :
    PrefixBound adj (fun x => shifted μ (f x)) (fun n => envelope D γ β (g.t n)) β ∧
    PrefixBound adj (fun x => shifted μ (f x)) (fun n => line D a b (g.t n)) β := by

  obtain ⟨Ω, m, η, B, hB, hgrid, _⟩ := whitehouse_grid g μ hm
  have hbound (x x' : X) (hxx : adj x x') := whitehouse_theorem_3_6
    B η hB (fixedClock g d) (f x) (f x') D γ β a b hD (hf x x' hxx)
      hγ hb hb' ha hc hab
  have transfer (ψ : ℝ → ℝ) (hp : ∀ t, 0 < t → 0 ≤ ψ t)
      (hs : ∀ x x', adj x x' →
        Boundary (fixedClock g d) (sequenceLaw (fixedClock g d) B η (f x))
          (sequenceLaw (fixedClock g d) B η (f x')) ψ β) :
      PrefixBound adj (fun x => shifted μ (f x)) (fun n => ψ (g.t n)) β := by
    refine ⟨?_, fun n => hp _ (g.pos n), hb.le, ?_⟩
    · intro x
      haveI : IsProbabilityMeasure μ := hm.1
      exact Measure.isProbabilityMeasure_map (by
        exact (measurable_pi_lambda _ (fun i =>
          measurable_const.add (measurable_pi_apply i))).aemeasurable)
    · intro x x' hxx
      have hbnd := hs x x' hxx
      rw [hgrid, hgrid] at hbnd
      apply le_trans _ hbnd
      apply measure_mono
      rintro w ⟨n, hn⟩
      refine ⟨n, ?_⟩
      simpa only [prefixLaw, fails, fixedClock, Real.coe_toNNReal _ (g.pos n).le]
        using (show _ ≤ _ from le_of_lt hn)
  constructor
  · apply transfer (envelope D γ β) _ (fun x x' h => (hbound x x' h).1)
    intro t ht
    unfold envelope mix
    positivity
  · apply transfer (line D a b) _ (fun x x' h => (hbound x x' h).2)
    intro t ht
    unfold line
    positivity
