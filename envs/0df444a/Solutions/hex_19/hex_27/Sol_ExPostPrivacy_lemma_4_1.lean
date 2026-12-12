-- Prove2me | solution 1 for ExPostPrivacy.lemma_4_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:26:17.337635+00:00
-- url     : https://prove2.me/submissions/c117491a-7cc8-49eb-8e88-40e3732db7a7
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_56.hex_fe.Thm_ExPostPrivacy_whitehouse_grid
import Theorems.hex_6e.hex_d6.Thm_ExPostPrivacy_whitehouse_proposition_B_1
import Definitions.hex_43.hex_52.Def_ExPostPrivacy_Terminal

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal
open ExPostPrivacy

private theorem push {d : ℕ} (P Q : Measure (Report d)) [IsFiniteMeasure Q]
    (f : ℕ × Vec d → ℝ≥0∞) (hf : Measurable f)
    (he : P = Q.withDensity (fun y => f (lastPair y))) : Reduces P Q := by
  have hm : Measurable (lastPair (d := d)) := by
    apply measurable_fst.prodMk
    exact measurable_from_prod_countable_right (fun i => measurable_pi_apply i)
  have hmap : P.map lastPair = (Q.map lastPair).withDensity f := by
    rw [he]
    ext S hS
    rw [Measure.map_apply hm hS, withDensity_apply _ (hm hS), withDensity_apply _ hS,
        setLIntegral_map hS hf hm]
  have hp : P ≪ Q := he ▸ withDensity_absolutelyContinuous _ _
  have hq : P.map lastPair ≪ Q.map lastPair := by
    rw [hmap]
    exact withDensity_absolutelyContinuous _ _
  refine ⟨hp,hq,?_⟩
  have h1 : P.rnDeriv Q =ᵐ[Q] fun y => f (lastPair y) := by
    rw [he]
    exact Measure.rnDeriv_withDensity Q (hf.comp hm)
  have h2 : (P.map lastPair).rnDeriv (Q.map lastPair) =ᵐ[Q.map lastPair] f := by
    rw [hmap]
    exact Measure.rnDeriv_withDensity _ hf
  filter_upwards [hp.ae_le h1, hp.ae_le (ae_of_ae_map hm.aemeasurable h2)] with y h k
  unfold logRatio
  rw [h,k]

theorem solution {d : ℕ} (g : Schedule) (μ : Measure (Trace d)) (hm : BrownianPath g μ)
    (s : Stop d) (a b : Vec d) :
    Reduces (s.law μ a) (s.law μ b) := by
  obtain ⟨Ω, inst, ν, B, hB, _, eq⟩ := whitehouse_grid g μ hm
  have h := whitehouse_proposition_B_1 B ν hB (fixedClock g d) s a b
  dsimp only at h
  rw [eq, eq] at h
  let f : ℕ × Vec d → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (normalAt a (g.t p.1) p.2 / normalAt b (g.t p.1) p.2)
  have hf : Measurable f := by
    have hg : Measurable g.t := measurable_of_countable _
    unfold f normalAt square
    fun_prop
  have : IsProbabilityMeasure μ := hm.1
  have : IsFiniteMeasure (s.law μ b) := by unfold Stop.law shifted; infer_instance
  refine push _ _ f hf ?_
  simpa only [f, lastPair, whenSeen, fixedClock, Real.coe_toNNReal _ (g.pos _).le] using h
