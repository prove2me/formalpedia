-- Prove2me | Definitions.hex_5c.hex_b4.Def_dusart_mesh_upper_group188
-- name    : dusart_mesh_upper_group188
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T22:59:30.316806+00:00
-- url     : https://prove2.me/theorems/5cb4b7b2-415a-4bf1-a189-c5b705cdf077
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_d4.hex_62.Def_dusart_mesh_upper_group188_part00
import Definitions.hex_df.hex_30.Def_dusart_mesh_upper_group188_part01
import Definitions.hex_be.hex_ff.Def_dusart_mesh_upper_group188_part02
import Definitions.hex_10.hex_45.Def_dusart_mesh_upper_group188_part03
import Definitions.hex_9c.hex_6d.Def_dusart_mesh_upper_group188_part04
import Definitions.hex_7e.hex_26.Def_dusart_mesh_upper_group188_part05
import Definitions.hex_5a.hex_ff.Def_dusart_mesh_upper_group188_part06
import Definitions.hex_4d.hex_29.Def_dusart_mesh_upper_group188_part07
import Definitions.hex_19.hex_f2.Def_dusart_mesh_upper_group188_part08
import Definitions.hex_e8.hex_75.Def_dusart_mesh_upper_group188_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g188 : DusartNumeric.GenericSpec 1542840576 1559617792 1542813931496581 1559595749109272 := by
 intro S step compose
 exact (compose (g188_part0 S step @compose) (compose (g188_part1 S step @compose) (compose (g188_part2 S step @compose) (compose (g188_part3 S step @compose) (compose (g188_part4 S step @compose) (compose (g188_part5 S step @compose) (compose (g188_part6 S step @compose) (compose (g188_part7 S step @compose) (compose (g188_part8 S step @compose) (g188_part9 S step @compose))))))))))
end DusartFinitePlain
#print axioms DusartFinitePlain.g188


