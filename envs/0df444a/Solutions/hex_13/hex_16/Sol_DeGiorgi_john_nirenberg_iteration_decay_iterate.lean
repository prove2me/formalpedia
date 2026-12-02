-- Prove2me | solution 1 for DeGiorgi.john_nirenberg_iteration_decay_iterate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:12:03.154199+00:00
-- url     : https://prove2.me/submissions/e86452a2-25f2-4658-9917-a1945d19851c

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution
    {E_lam : ℝ → Set E} {A : ℝ} (hA : 0 < A) {θ : ℝ}
    (h_decay : ∀ lam : ℝ, 0 < lam → volume (E_lam (lam + A)) ≤ ENNReal.ofReal θ * volume (E_lam lam))
    (lam : ℝ) (hlam : 0 < lam) (n : ℕ) :
    volume (E_lam (lam + n * A)) ≤ ENNReal.ofReal θ ^ n * volume (E_lam lam) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      have hlam_n_pos : 0 < lam + n * A := by positivity
      have h_step : volume (E_lam (lam + ↑(n + 1) * A)) ≤
          ENNReal.ofReal θ * volume (E_lam (lam + n * A)) := by
        have : lam + ↑(n + 1) * A = (lam + ↑n * A) + A := by
          push_cast
          ring
        rw [this]
        exact h_decay _ hlam_n_pos
      calc
        volume (E_lam (lam + ↑(n + 1) * A))
            ≤ ENNReal.ofReal θ * volume (E_lam (lam + ↑n * A)) := h_step
        _ ≤ ENNReal.ofReal θ * (ENNReal.ofReal θ ^ n * volume (E_lam lam)) := by
            gcongr
        _ = ENNReal.ofReal θ ^ (n + 1) * volume (E_lam lam) := by
            ring
end DeGiorgi
