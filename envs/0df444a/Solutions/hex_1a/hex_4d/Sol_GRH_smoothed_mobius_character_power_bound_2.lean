-- Prove2me | solution 2 for GRH.smoothed_mobius_character_power_bound
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T15:47:36.72067+00:00
-- url     : https://prove2.me/submissions/5f7befc0-c941-494d-815c-595ea78980ff
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_a7.hex_a6.Def_OAI_NumberTheory_DirichletL_Mellin_ExponentialSmoothing
import Theorems.hex_db.hex_ca.Thm_GRH_fixed_modulus_moebius_cancellation_iff_finite_dyadic_binomial_tests
import Theorems.hex_70.hex_41.Thm_GRH_finite_dyadic_binomial_moebius_power_bound_in_a_reduced_class

open Filter Asymptotics

theorem solution
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (σ : ℝ)
    (hhalf : (1 / 2 : ℝ) < σ) (hone : σ < 1) :
    (fun D : ℝ => OAI.ShortDraftMellin.mobiusExpSum χ D⁻¹) =O[atTop]
      (fun D : ℝ => D ^ σ) := by 
  exact (GRH.fixed_modulus_moebius_cancellation_iff_finite_dyadic_binomial_tests.1 q).2 σ
    ((by norm_num : (0:ℝ)≤1/2).trans hhalf.le)
    (fun a ha => GRH.finite_dyadic_binomial_moebius_power_bound_in_a_reduced_class q a ha σ hhalf hone) χ
