-- Prove2me | Definitions.hex_c6.hex_52.Def_dusart_mesh_upper_group405
-- name    : dusart_mesh_upper_group405
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-16T23:42:15.092982+00:00
-- url     : https://prove2.me/theorems/c652dd6a-34f8-4610-82f1-8d852af48c0b
-- title:
--   Dusart finite mesh: generic_aggregate
-- statement:
--   The generic_aggregate component of the finite certificate for the fourth-power logarithmic Chebyshev theta bound. This module supplies the data structures and necessary proved helper interfaces used by the finite verification. All supporting claims in this file include complete Lean proofs; imported platform theorems are already proved.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J. 45 (2018), 227–251, Theorem 4.2 (k=4, eta=151.3, x0=2), pp. 234–237; DOI 10.1007/s11139-016-9839-4. Supporting finite mesh and proper-divisor certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_ec.hex_ee.Def_dusart_mesh_upper_group405_part00
import Definitions.hex_af.hex_ba.Def_dusart_mesh_upper_group405_part01
import Definitions.hex_33.hex_17.Def_dusart_mesh_upper_group405_part02
import Definitions.hex_4a.hex_d8.Def_dusart_mesh_upper_group405_part03
import Definitions.hex_80.hex_12.Def_dusart_mesh_upper_group405_part04
import Definitions.hex_68.hex_fe.Def_dusart_mesh_upper_group405_part05
import Definitions.hex_03.hex_40.Def_dusart_mesh_upper_group405_part06
import Definitions.hex_37.hex_8e.Def_dusart_mesh_upper_group405_part07
import Definitions.hex_2d.hex_4f.Def_dusart_mesh_upper_group405_part08
import Definitions.hex_a8.hex_b9.Def_dusart_mesh_upper_group405_part09
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartFinitePlain
theorem g405 : DusartNumeric.GenericSpec 5183496448 5200273664 5183416133688568 5200199843941439 := by
 intro S step compose
 exact (compose (g405_part0 S step @compose) (compose (g405_part1 S step @compose) (compose (g405_part2 S step @compose) (compose (g405_part3 S step @compose) (compose (g405_part4 S step @compose) (compose (g405_part5 S step @compose) (compose (g405_part6 S step @compose) (compose (g405_part7 S step @compose) (compose (g405_part8 S step @compose) (g405_part9 S step @compose))))))))))
end DusartFinitePlain


