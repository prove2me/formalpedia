-- Prove2me | solution 1 for GRH.subexponential_centered_moebius_square_order_bounds_on_disjoint_windows
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T14:29:53.376604+00:00
-- url     : https://prove2.me/submissions/66dd9e10-7e49-4500-9431-822c04571430
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_5c.hex_b8.Thm_GRH_centered_moebius_power_bound_iff_one_sample_per_dyadic_square_block
import Theorems.hex_8f.hex_1e.Thm_GRH_centered_moebius_cancellation_at_one_square_in_each_dyadic_block
import Theorems.hex_ca.hex_1d.Thm_GRH_power_cancellation_iff_square_order_tests_on_disjoint_logarithmic_windows

theorem solution :
    ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ m : ℕ,
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j N : ℕ,
      (j:ℝ)^2 ≤ Real.log ((N:ℝ)+1)/2 → Real.log ((N:ℝ)+1)/2 < ((j:ℝ)+1)^2 →
      |GRH.centeredMoebiusBilinear q a N|/((N:ℝ)+1) *
        ((Real.log ((N:ℝ)+1)/2)^(j^2)/((j^2).factorial:ℝ)) ≤
        C*Real.exp ((j:ℝ)^2/((m:ℝ)+1)) := by
  intro q _ a ha
  apply (GRH.power_cancellation_iff_square_order_tests_on_disjoint_logarithmic_windows (GRH.centeredMoebiusBilinear q a)).1
  intro σ hhalf hone
  exact (GRH.centered_moebius_power_bound_iff_one_sample_per_dyadic_square_block q a σ hhalf.le hone.le).2
    (GRH.centered_moebius_cancellation_at_one_square_in_each_dyadic_block q a ha σ hhalf hone)
