-- Prove2me | solution 1 for SYK.GaussianChaos.hermite_aeval_sign
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:03:22.089013+00:00
-- url     : https://prove2.me/submissions/ec445560-aef4-4246-89f3-cbdeaf1424cb

module
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Theorems.hex_97.hex_e2.Thm_SYK_GaussianChaos_hermite_aeval_neg

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open MeasureTheory ProbabilityTheory
open SYK SYK.GaussianChaos
namespace SYK.GaussianChaos
theorem _root_.solution (n : ℕ) (c x : ℝ) (hc : c = 1 ∨ c = -1) :
    Polynomial.aeval (c * x) (Polynomial.hermite n) =
      c ^ n * Polynomial.aeval x (Polynomial.hermite n) := by
  rcases hc with rfl | rfl
  · simp
  · rw [neg_one_mul, hermite_aeval_neg]
end SYK.GaussianChaos
