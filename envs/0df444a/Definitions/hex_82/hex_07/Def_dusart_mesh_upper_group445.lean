-- Prove2me | Definitions.hex_82.hex_07.Def_dusart_mesh_upper_group445
-- name    : dusart_mesh_upper_group445
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:46:35.056982+00:00
-- url     : https://prove2.me/theorems/8207cc88-b1c1-4085-9268-e056eb070969
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_aa.hex_ec.Def_dusart_mesh_upper_group445_part00
import Definitions.hex_05.hex_94.Def_dusart_mesh_upper_group445_part01
import Definitions.hex_f9.hex_3c.Def_dusart_mesh_upper_group445_part02
import Definitions.hex_63.hex_44.Def_dusart_mesh_upper_group445_part03
import Definitions.hex_c9.hex_f5.Def_dusart_mesh_upper_group445_part04
import Definitions.hex_45.hex_3b.Def_dusart_mesh_upper_group445_part05
import Definitions.hex_59.hex_cb.Def_dusart_mesh_upper_group445_part06
import Definitions.hex_5d.hex_49.Def_dusart_mesh_upper_group445_part07
import Definitions.hex_84.hex_42.Def_dusart_mesh_upper_group445_part08
import Definitions.hex_f9.hex_49.Def_dusart_mesh_upper_group445_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g445 : DusartNumeric.GenericSpec 5854585088 5871362304 5854511085957176 5871297784381930 := by
 intro S step compose
 exact (compose (g445_part0 S step @compose) (compose (g445_part1 S step @compose) (compose (g445_part2 S step @compose) (compose (g445_part3 S step @compose) (compose (g445_part4 S step @compose) (compose (g445_part5 S step @compose) (compose (g445_part6 S step @compose) (compose (g445_part7 S step @compose) (compose (g445_part8 S step @compose) (g445_part9 S step @compose))))))))))
end DusartFinitePlain


