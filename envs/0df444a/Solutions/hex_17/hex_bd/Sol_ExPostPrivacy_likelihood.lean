-- Prove2me | solution 1 for ExPostPrivacy.likelihood
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:27:53.602735+00:00
-- url     : https://prove2.me/submissions/e6158a91-73c1-4ff4-bc83-860febcb9028
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_56.hex_fe.Thm_ExPostPrivacy_whitehouse_grid
import Theorems.hex_ff.hex_ba.Thm_ExPostPrivacy_whitehouse_lemma_3_3
import Definitions.hex_8d.hex_64.Def_ExPostPrivacy_Refinement

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal
open ExPostPrivacy

private theorem ratio {d : ℕ} (t : ℝ) (ht : 0 < t) (a b y : Vec d) :
    normalAt a t y / normalAt b t y = Real.exp (driftLoss t (a-b) (y-a)) := by
  have hsq : square (y-b) =
      square (y-a) + square (a-b) + 2 * (∑ i, (a-b) i * (y-a) i) := by
    simp only [square, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.sub_apply]
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold normalAt driftLoss
  rw [mul_div_mul_left _ _ (by positivity), ← Real.exp_sub, hsq]
  congr 1
  field_simp
  ring

theorem solution {d : ℕ} (g : Schedule) (μ : Measure (Trace d)) (hm : BrownianPath g μ)
    (s : Stop d) (a b : Vec d) :
    s.law μ a ≪ s.law μ b ∧
    ∀ᵐ y ∂(s.law μ a), (s.law μ a).rnDeriv (s.law μ b) y =
      ENNReal.ofReal (Real.exp (driftLoss (g.t y.1) (a-b) (y.2 y.1 - a))) := by
  obtain ⟨Ω, inst, ν, B, hB, _, eq⟩ := whitehouse_grid g μ hm
  have h := (whitehouse_lemma_3_3 B ν hB (fixedClock g d) s a b).1
  rw [eq,eq] at h
  refine ⟨h.1, ?_⟩
  filter_upwards [h.2.2] with y hy
  rw [hy, show whenSeen (fixedClock g d) y = g.t y.1 from
    Real.coe_toNNReal _ (g.pos y.1).le, ratio _ (g.pos y.1)]
