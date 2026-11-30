-- Prove2me | solution 1 for OAI.PiExponent.AdmissibleFormalInterpolation.coeff_product_constant_shift_top_of_canonical_exponent
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-16T18:27:05.715889+00:00
-- url     : https://prove2.me/submissions/a78c1e72-fa26-4df0-8a8e-e619c41e3f54

import Definitions.hex_a2.hex_f2.Def_OAI_PiExponent_FormalJetShear
import Theorems.hex_8d.hex_02.Thm_OAI_PiExponent_AdmissibleFormalInterpolation_coeff_constant_shift_pow_support_top
import Theorems.hex_c6.hex_de.Thm_OAI_PiExponent_AdmissibleFormalInterpolation_coeff_prod_eq_one_of_support_bounds

open scoped BigOperators

theorem solution
    {σ : Type*} [DecidableEq σ] {m : ℕ}
    (v : Fin m → σ) (c : Fin m → ℂ) (e : Fin m → ℕ) :
    MvPowerSeries.coeff (∑ i : Fin m, Finsupp.single (v i) (e i))
        (∏ i : Fin m,
          (MvPowerSeries.X (v i) + MvPowerSeries.C (c i)) ^ (e i)) = 1 := by
  classical
  apply OAI.PiExponent.AdmissibleFormalInterpolation.coeff_prod_eq_one_of_support_bounds
      (s := Finset.univ)
      (f := fun i => (MvPowerSeries.X (v i) + MvPowerSeries.C (c i)) ^ (e i))
      (d := fun i => Finsupp.single (v i) (e i))
  · intro i hi k hk
    exact (OAI.PiExponent.AdmissibleFormalInterpolation.coeff_constant_shift_pow_support_top
      (v i) (c i) (e i)).2 k hk
  · intro i hi
    exact (OAI.PiExponent.AdmissibleFormalInterpolation.coeff_constant_shift_pow_support_top
      (v i) (c i) (e i)).1