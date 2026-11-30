-- Prove2me | solution 1 for PalomarDimitrov.conjecture3EqualityIffPrime
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T09:06:33.8898+00:00
-- url     : https://prove2.me/submissions/0314575b-1fcf-40b1-8570-5f745ec1ebb1

import Definitions.hex_37.hex_74.Def_FrontierMathLean_DimitrovConjecture1Equality
import Definitions.hex_f6.hex_a5.Def_FrontierMathLean_DimitrovConjecture3Equality
import Definitions.hex_d0.hex_1a.Def_DimitrovConjectures_Solution
import Theorems.hex_40.hex_8a.Thm_FrontierMathLean_dedekindPsi_one
import Theorems.hex_1c.hex_d1.Thm_FrontierMathLean_dedekindPsi_zero
import Theorems.hex_24.hex_01.Thm_FrontierMathLean_dimitrovConjecture3_eq_iff_prime
attribute [local simp] FrontierMathLean.dedekindPsi_one
attribute [local simp] FrontierMathLean.dedekindPsi_zero



set_option autoImplicit false
open Finset
open scoped ArithmeticFunction.sigma
open PalomarDimitrov
namespace PalomarDimitrov
theorem _root_.solution (k n : ℕ) (hk : 1 ≤ k) (hn : 2 ≤ n) :
    (((4 * ((n : ℚ) + 1) ^ (2 * k)
            + (((n : ℚ) ^ 2 - 1) ^ k)
            + ((n : ℚ) - 1) ^ (2 * k)) /
          (2 * (((n : ℚ) + 1) ^ (2 * k)
            + (((n : ℚ) ^ 2 - 1) ^ k))) =
        (n.totient : ℚ) ^ k /
            ((dedekindPsi n : ℚ) ^ k
              + (sigmaOne n : ℚ) ^ k) +
          (dedekindPsi n : ℚ) ^ k /
            ((n.totient : ℚ) ^ k
              + (sigmaOne n : ℚ) ^ k) +
          (sigmaOne n : ℚ) ^ k /
            ((n.totient : ℚ) ^ k + (dedekindPsi n : ℚ) ^ k))) ↔
      n.Prime := by
  simpa only [dedekindPsi, FrontierMathLean.dedekindPsi, sigmaOne] using
    FrontierMathLean.dimitrovConjecture3_eq_iff_prime k n hk hn
end PalomarDimitrov
