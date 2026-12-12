-- Prove2me | solution 2 for WoodallGCD.tau4_rho3_chain4_direct_closure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:50:05.615182+00:00
-- url     : https://prove2.me/submissions/56d563e7-20ff-4fe2-806d-738c90bc82d9

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem solution (d0 d1 d2 d3 : Int) (hsum : d0 + d1 + d2 + d3 = 3) :
    (1 - d2 - 2 * d1 ≥ 0) ∨ (1 - d3 - 2 * d2 ≥ 0) ∨
    (1 - d0 - 2 * d3 ≥ 0) ∨ (1 - d1 - 2 * d0 ≥ 0) := by
  cases (inferInstance : Decidable (1 - d2 - 2 * d1 ≥ 0)) with
  | isTrue h1 => exact Or.inl h1
  | isFalse h1 =>
    cases (inferInstance : Decidable (1 - d3 - 2 * d2 ≥ 0)) with
    | isTrue h2 => exact Or.inr (Or.inl h2)
    | isFalse h2 =>
      cases (inferInstance : Decidable (1 - d0 - 2 * d3 ≥ 0)) with
      | isTrue h3 => exact Or.inr (Or.inr (Or.inl h3))
      | isFalse h3 =>
        cases (inferInstance : Decidable (1 - d1 - 2 * d0 ≥ 0)) with
        | isTrue h4 => exact Or.inr (Or.inr (Or.inr h4))
        | isFalse h4 =>
          -- All four sums are ≥ 2 and sum to 9 => exactly one is 3 and three are 2 => 15*d_k = 18!
          cases (inferInstance : Decidable (2 * d0 + d1 = 3)) with
          | isTrue e1 => exfalso; omega
          | isFalse e1 =>
            cases (inferInstance : Decidable (2 * d1 + d2 = 3)) with
            | isTrue e2 => exfalso; omega
            | isFalse e2 =>
              cases (inferInstance : Decidable (2 * d2 + d3 = 3)) with
              | isTrue e3 => exfalso; omega
              | isFalse e3 => exfalso; omega
