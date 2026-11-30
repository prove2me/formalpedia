-- Prove2me | solution 1 for FactorialHypergraph.sieve_product_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:38:51.933101+00:00
-- url     : https://prove2.me/submissions/fe79b057-62f4-431f-abf3-f604a9637c22

import Definitions.hex_75.hex_2d.Def_FactorialHypergraph_A3Sieve
import Definitions.hex_da.hex_d5.Def_FactorialHypergraph_A3SieveAudit

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {P : Finset ℕ} {rho : ℕ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ ℓ ∈ P, rho ℓ / (ℓ : ℝ) ≤ 1 - ε) :
    0 ≤ ∏ ℓ ∈ P, (1 - rho ℓ / (ℓ : ℝ)) := by
  refine Finset.prod_nonneg (fun ℓ hl => ?_)
  have := h ℓ hl
  linarith
end FactorialHypergraph
