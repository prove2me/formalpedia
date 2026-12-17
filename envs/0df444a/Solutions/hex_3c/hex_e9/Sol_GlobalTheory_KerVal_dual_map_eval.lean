-- Prove2me | solution 1 for GlobalTheory.KerVal.dual_map_eval
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T05:57:09.014108+00:00
-- url     : https://prove2.me/submissions/2cda6c79-521a-4473-ba59-6ad7edff6298

import Mathlib
set_option maxHeartbeats 400000

open NumberField IsDedekindDomain Matrix
noncomputable section
open MvPolynomial

theorem solution {σ V k : Type} [Field k] (χ : Module.Dual k (MvPolynomial σ k)) (p : MvPolynomial σ (MvPolynomial V k)) (x : V → k) :
    MvPolynomial.eval x (∑ m ∈ p.support, coeff m p * C (χ (monomial m 1))) = χ (MvPolynomial.map (MvPolynomial.eval x) p) := by
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, MvPolynomial.map_monomial, map_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  have : MvPolynomial.monomial m (MvPolynomial.eval x (coeff m p)) = (MvPolynomial.eval x (coeff m p)) • (monomial m (1 : k)) := by
    rw [MvPolynomial.smul_monomial]; simp
  rw [this, map_smul, smul_eq_mul, map_mul, MvPolynomial.eval_C]

