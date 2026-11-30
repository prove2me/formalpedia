-- Prove2me | solution 1 for GRH.cofinal_balanced_moebius_prime_window_power_bound
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T19:33:49.57806+00:00
-- url     : https://prove2.me/submissions/e3e70262-71a1-4da2-9e98-80b7c32972fa
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_4e.hex_4b.Def_GRH_BalancedMoebius
import Theorems.hex_43.hex_8c.Thm_GRH_exact_prime_dilation_cancellation_in_centered_balanced_factors
import Theorems.hex_13.hex_44.Thm_GRH_cofinal_balanced_factor_power_bound_after_prime_dilation

open Finset GRH.BalancedMoebius GRH.OneSidedMoebius GRH.FactorialMoebius

theorem solution : cofinal := by
  exact GRH.exact_prime_dilation_cancellation_in_centered_balanced_factors.2.2.mpr
    GRH.cofinal_balanced_factor_power_bound_after_prime_dilation
