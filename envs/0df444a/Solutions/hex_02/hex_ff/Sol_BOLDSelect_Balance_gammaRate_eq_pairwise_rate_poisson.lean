-- Prove2me | solution 1 for BOLDSelect.Balance.gammaRate_eq_pairwise_rate_poisson
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T16:32:34.184603+00:00
-- url     : https://prove2.me/submissions/bb1fe3d8-aaa8-4b0f-a8e2-96bec8bb4da3

import Theorems.hex_64.hex_cc.Thm_BOLDSelect_Balance_gammaRate_poisson
import Theorems.hex_41.hex_7e.Thm_BOLDSelect_Balance_poisson_pairwise_rate_unique_minimizer

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (lam : Fin M → ℝ) (hlam : ∀ x, 0 < lam x) (xstar w : Fin M) (hw : lam w < lam xstar)
    (N : Fin M → ℕ) (h1 : 0 < N xstar) (h2 : 0 < N w) :
    gammaRate Fam N lam xstar w =
      ⨅ v ∈ Icc (lam w) (lam xstar), (N xstar : ℝ≥0∞) * rateE Fam xstar v (lam xstar) +
        (N w : ℝ≥0∞) * rateE Fam w v (lam w) := by
  have hγ : ∀ x, (0 : ℝ) < max (N x : ℝ) 1 := fun x => lt_max_of_lt_right one_pos
  have e1 : max (N xstar : ℝ) 1 = N xstar := max_eq_left (by exact_mod_cast h1)
  have e2 : max (N w : ℝ) 1 = N w := max_eq_left (by exact_mod_cast h2)
  have h := poisson_pairwise_rate_unique_minimizer Fam hFam lam hlam xstar w hw
    (fun x => max (N x : ℝ) 1) hγ
  dsimp only at h
  rw [e1, e2, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast] at h
  have hr := (gammaRate_poisson Fam hFam N lam xstar w (hlam _) (hlam _) (by omega) _ rfl).1
  unfold gammaRate
  rw [hr]
  exact h.2.1


