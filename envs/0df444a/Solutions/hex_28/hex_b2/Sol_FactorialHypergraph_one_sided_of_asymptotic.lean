-- Prove2me | solution 1 for FactorialHypergraph.one_sided_of_asymptotic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:18:28.43339+00:00
-- url     : https://prove2.me/submissions/4fbe8e2b-224a-4f8a-b2e1-b993ba99ca7d

import Definitions.hex_75.hex_2d.Def_FactorialHypergraph_A3Sieve
import Definitions.hex_da.hex_d5.Def_FactorialHypergraph_A3SieveAudit

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {S M R θ c : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R)
    (h : S ≤ (1 + θ) * M + c * R) :
    S ≤ max (1 + θ) c * (M + R) := by
  have h1 : (1 + θ) * M ≤ max (1 + θ) c * M :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hM
  have h2 : c * R ≤ max (1 + θ) c * R :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hR
  nlinarith
end FactorialHypergraph
