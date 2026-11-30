-- Prove2me | Definitions.hex_c9.hex_d5.Def_dusart_mesh_upper_group146
-- name    : dusart_mesh_upper_group146
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:57:40.767037+00:00
-- url     : https://prove2.me/theorems/c9d5dfe9-2fbc-4679-a7cd-0cb4c3e560b0
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_d0.hex_9f.Def_dusart_mesh_upper_group146_part00
import Definitions.hex_f3.hex_07.Def_dusart_mesh_upper_group146_part01
import Definitions.hex_1e.hex_90.Def_dusart_mesh_upper_group146_part02
import Definitions.hex_dc.hex_5e.Def_dusart_mesh_upper_group146_part03
import Definitions.hex_ba.hex_0e.Def_dusart_mesh_upper_group146_part04
import Definitions.hex_7e.hex_6f.Def_dusart_mesh_upper_group146_part05
import Definitions.hex_d9.hex_94.Def_dusart_mesh_upper_group146_part06
import Definitions.hex_33.hex_c1.Def_dusart_mesh_upper_group146_part07
import Definitions.hex_ff.hex_b9.Def_dusart_mesh_upper_group146_part08
import Definitions.hex_07.hex_3b.Def_dusart_mesh_upper_group146_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g146 : DusartNumeric.GenericSpec 838197504 854974720 838177896673063 854955660176134 := by
 intro S step compose
 exact (compose (g146_part0 S step @compose) (compose (g146_part1 S step @compose) (compose (g146_part2 S step @compose) (compose (g146_part3 S step @compose) (compose (g146_part4 S step @compose) (compose (g146_part5 S step @compose) (compose (g146_part6 S step @compose) (compose (g146_part7 S step @compose) (compose (g146_part8 S step @compose) (g146_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g146


