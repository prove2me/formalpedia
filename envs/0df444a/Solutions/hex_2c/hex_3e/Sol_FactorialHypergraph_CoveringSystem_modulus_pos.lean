-- Prove2me | solution 1 for FactorialHypergraph.CoveringSystem.modulus_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:40:03.823989+00:00
-- url     : https://prove2.me/submissions/7cdf8ced-d9fc-452a-9070-cee56f37c031

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_6b.hex_1c.Def_FactorialHypergraph_CRTCover

set_option autoImplicit true
open FactorialHypergraph
open Finset
variable {L : ℕ}
namespace FactorialHypergraph
namespace CoveringSystem
theorem _root_.solution (S : CoveringSystem L) : 0 < S.modulus := by
  refine Finset.prod_pos ?_
  intro q hq
  exact (S.prime_mem q hq).pos
end CoveringSystem
end FactorialHypergraph
