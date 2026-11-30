-- Prove2me | solution 1 for AnonymousDirectedCounting.Exact.optimal_counting_time
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:29:20.899065+00:00
-- url     : https://prove2.me/submissions/6972bca5-3bfe-402d-bd08-8c13a4c3536a

import Mathlib
import Definitions.hex_a7.hex_c4.Def_AnonymousDirectedCounting_Exact_Protocols
import Definitions.hex_b3.hex_23.Def_AnonymousDirectedCounting_Exact_LocalCost
import Theorems.hex_0c.hex_5f.Thm_AnonymousDirectedCounting_Exact_sharp_upper_bound
import Theorems.hex_73.hex_c6.Thm_AnonymousDirectedCounting_Exact_sharp_lower_bound
import Theorems.hex_28.hex_66.Thm_AnonymousDirectedCounting_Exact_sharp_polynomial_implementation

set_option autoImplicit false

universe u

open AnonymousDirectedCounting.Exact

theorem solution :
    (∀ (n : ℕ) (G : NetworkModel n), Admissible G →
      SimultaneousCountingAt sharpProtocol G (sharpTime n G.leaders.card)) ∧
    (∀ (S : Type u) (A : Protocol S), SolvesCounting A →
      ∀ n ell : ℕ, 1 ≤ ell → ell ≤ n →
        ∃ G : NetworkModel n, Admissible G ∧ G.leaders.card = ell ∧
          ∀ t : ℕ, AllHalted A G t → sharpTime n ell ≤ t) ∧
    HasPolynomialBinaryImplementation sharpProtocol :=
  ⟨sharp_upper_bound, sharp_lower_bound.{u}, sharp_polynomial_implementation⟩
